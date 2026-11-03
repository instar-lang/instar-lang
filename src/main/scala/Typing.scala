package instar.typing

import instar.syntax.*
import Expr.*
import Stage.*
import StageConstraints.*
import Type.*

object Counter:
  private var count: Int = 0
  def reset(): Unit = count = 0
  def fresh: String =
    val c = count
    count += 1
    s"$$s$c"

final class TypeException(message: String) extends RuntimeException(message)

private case class Ctx(
  env: Map[String, Type] = Map(),
  stEnv: Map[String, Set[StageConstraint]] = Map(),
):
  def +(xt: (String, Type)): Ctx = copy(env = env + xt)
  def +(s: String, cs: List[StageConstraint]): Ctx =
    assert(!containsStVar(s), s"stage variable `$s` is already bound")
    val extended = copy(stEnv = stEnv + (s -> cs.toSet))
    cs.foreach { c => WF.check(extended, c.lower); WF.check(extended, c.upper) }
    extended
  def constraints: List[StageConstraint] = stEnv.valuesIterator.flatten.toSet.toList
  def containsVar(x: String): Boolean = env.contains(x)
  def containsStVar(x: String): Boolean = stEnv.contains(x)
  def apply(x: String): Type = env(x)

private object WF:
  def check(ctx: Ctx, st: Stage): Unit =
    st match
      case SNum(1) | SNum(2) => ()
      case SNum(n) => fail(s"unsupported stage $n; expected 1 or 2")
      case SVar(s) => assert(ctx.containsStVar(s), s"unbound stage variable `$s`")
      case SJoin(a, b) =>
        check(ctx, a)
        check(ctx, b)
      case SCase(c, a, b) =>
        check(ctx, c)
        check(ctx, a)
        check(ctx, b)

  def check(ctx: Ctx, ty: Type): Unit =
    val st = ty.stage
    check(ctx, st)
    ty.base match
      case TInt | TBool | TUnit => ()
      case TFun(arg, ret, effect) =>
        check(ctx, arg)
        check(ctx, ret)
        check(ctx, effect)
        ctx.constraints.assertStLeq(st, arg.stage)
        ctx.constraints.assertStLeq(st, ret.stage)
        assert((StageConstraint(Dyn, st) :: ctx.constraints).implyStEq(effect, Sta),
          "a stage-2 function must have a pure latent effect")
      case TRef(inner) =>
        check(ctx, inner)
        ctx.constraints.assertStLeq(st, inner.stage)
      case TForallSt(s, body, constraints, effect) =>
        assert(ctx.constraints.implyStEq(st, Sta), "stage abstractions must be at stage 1")
        if ctx.containsStVar(s) then
          val fresh = Counter.fresh
          val inner = ctx + (fresh, Subst.constraints(constraints, s, SVar(fresh)))
          check(inner, Subst.ty(body, s, SVar(fresh)))
          check(inner, Stage.substitute(effect, s, SVar(fresh)))
        else
          val inner = ctx + (s, constraints)
          check(inner, body)
          check(inner, effect)
      case TAt(_, _) => fail("unexpected outer type annotation")

trait Typing:
  def infer(expr: Expr): Expr
  def check(expr: Expr, expected: Type): Expr

class CoreTyping extends Typing:
  def infer(expr: Expr): Expr = infer(Ctx(), expr)

  def check(expr: Expr, expected: Type): Expr =
    val ctx = Ctx()
    WF.check(ctx, expected)
    check(ctx, expr, expected)

  protected final def infer(ctx: Ctx, expr: Expr): Expr =
    expr match
      case EUnit => EUnit.withType(TUnit, Sta)
      case ENum(i) => ENum(i).withType(TInt)
      case EBool(b) => EBool(b).withType(TBool)
      case EVar(x) =>
        assert(ctx.containsVar(x), s"unbound variable `$x`")
        EVar(x).withType(ctx(x))
      case e: ELam => inferLam(ctx, e)
      case lam: ESLam if ctx.containsStVar(lam.s) => infer(ctx, freshenStageBinder(lam))
      case ESLam(s, body, constraints) =>
        val typed = infer(ctx + (s, constraints), body)
        ESLam(s, typed, constraints).withType(TForallSt(s, typed.ty.get, constraints, typed.effect))
      case ESApp(e, st) =>
        WF.check(ctx, st)
        val typed = infer(ctx, e)
        ctx.constraints.assertStLeq(typed.ty.get.stage, Sta)
        typed.ty.get.base match
          case TForallSt(s, body, constraints, effect) =>
            Subst.constraints(constraints, s, st).foreach(c => ctx.constraints.assertStLeq(c.lower, c.upper))
            ESApp(typed, st).withType(Subst.ty(body, s, st),
              typed.effect | Stage.substitute(effect, s, st))
          case other => fail(s"expected a stage-polymorphic type, found $other")
      case e: EApp => inferApp(ctx, e)
      case e: ELift => inferLift(ctx, e)
      case ERun(e) =>
        val typed = infer(Ctx(), e)
        assert(Nil.implyStEq(typed.ty.get.stage, Dyn), s"`run` expects stage 2, found ${typed.ty.get}")
        ERun(typed).withType(typed.ty.get.erase)
      case EEffCast(e, to) =>
        WF.check(ctx, to)
        val typed = infer(ctx, e)
        ctx.constraints.assertStLeq(typed.effect, to)
        EEffCast(typed, to).withType(typed.ty.get, to)

      case EArrAlloc(_, _, _) | EArrGet(_, _, _) | EArrSet(_, _, _, _) | EArrLen(_, _) =>
        fail("arrays are not implemented in the type checker yet")
      case ETLam(_, _) | ETApp(_, _) =>
        fail("type polymorphism (`tfun[T]` / `e[T]`) is not implemented in the type checker yet")
      case EPack(_, _) | EUnpack(_, _, _, _) =>
        fail("existential types (`pack` / `unpack`) are not implemented in the type checker yet")
      case ETypeDecl(_, _, _, _) | ECon(_, _) | EMatch(_, _) =>
        fail("ADTs are not implemented in the type checker yet")
      case e: ELet => inferLet(ctx, e)
      case e: ELetRec => inferLetRec(ctx, e)
      case e: ECond => inferCond(ctx, e)
      case e: EBinOp => inferBin(ctx, e)
      case e: EUnaryOp => inferUnary(ctx, e)
      case e: EAlloc => inferAlloc(ctx, e)
      case e: EDeref => inferDeref(ctx, e)
      case e: EAssign => inferAssign(ctx, e)
      case e: EAscribe => inferAscribe(ctx, e)
      case ELoc(_) => fail("cannot type-check internal location expressions")
      case EIsApp(e) =>
        val typed = infer(ctx, e)
        assert(ctx.constraints.implyStEq(typed.ty.get.stage, Dyn), "`isApp` expects stage 2")
        EIsApp(typed).withType(TBool, typed.effect)
      case ECBNApp(e1, e2) =>
        val typedFun = infer(ctx, e1)
        typedFun.ty.get.base match
          case TFun(arg, ret, effect) =>
            val typedArg = check(ctx, e2, arg)
            ECBNApp(typedFun, typedArg).withType(ret,
              typedFun.effect | typedArg.effect | effect | typedFun.ty.get.stage)
          case other => fail(s"expected a function, found $other")
      case EBNLam(x, Some(arg), body, retTy) =>
        WF.check(ctx, arg)
        val typed = retTy match
          case Some(ret) =>
            WF.check(ctx, ret)
            check(ctx + (x -> arg), body, ret)
          case None => infer(ctx + (x -> arg), body)
        EBNLam(x, Some(arg), typed, typed.ty).withType(TFun(arg, typed.ty.get, typed.effect))
      case EBNLam(_, None, _, _) => fail("cannot infer a by-name lambda without a parameter type")

  protected def check(ctx: Ctx, expr: Expr, expected: Type): Expr =
    expr match
      case ELam(x, None, body, retTy) =>
        expected.base match
          case TFun(arg, ret, effect) =>
            assert(ctx.constraints.implyStEq(expected.stage, Sta), "a core lambda must be at stage 1")
            retTy.foreach { ty =>
              WF.check(ctx, ty)
              assert(ctx.constraints.implyTyEq(ty, ret), s"lambda result annotation $ty does not match $ret")
            }
            val typed = check(ctx + (x -> arg), body, ret)
            assert(ctx.constraints.implyStEq(typed.effect, effect), "lambda body effect does not match its type")
            ELam(x, None, typed, retTy).withType(expected)
          case _ => fail(s"expected a function type for a core lambda, found $expected")
      case _ =>
        val typed = infer(ctx, expr)
        assert(ctx.constraints.implyTyEq(typed.ty.get, expected),
          s"type mismatch: found ${typed.ty.get}, expected $expected")
        typed.withType(expected)

  protected def inferLam(ctx: Ctx, expr: ELam): Expr =
    expr match
      case ELam(x, Some(arg), body, retTy) =>
        WF.check(ctx, arg)
        val typed = retTy match
          case Some(ret) =>
            WF.check(ctx, ret)
            check(ctx + (x -> arg), body, ret)
          case None => infer(ctx + (x -> arg), body)
        ELam(x, Some(arg), typed, retTy).withType(TFun(arg, typed.ty.get, typed.effect))
      case ELam(_, None, _, _) =>
        val expected = expr.ty.getOrElse(fail("cannot infer a core lambda without a parameter type"))
        WF.check(ctx, expected)
        check(ctx, expr, expected)

  protected def inferApp(ctx: Ctx, expr: EApp): Expr =
    val st = expr.st.getOrElse(fail("core applications require an explicit stage"))
    WF.check(ctx, st)
    val typedFun = infer(ctx, expr.e1)
    val funTy = typedFun.ty.get
    assert(ctx.constraints.implyStEq(funTy.stage, st),
      s"function stage ${funTy.stage} does not match application stage $st")
    funTy.base match
      case TFun(arg, ret, effect) =>
        val typedArg = check(ctx, expr.e2, arg)
        EApp(typedFun, typedArg, Some(st)).withType(ret, typedFun.effect | typedArg.effect | effect | st)
      case _ => fail(s"expected a function, found $funTy")

  protected def inferLift(ctx: Ctx, expr: ELift): Expr =
    val typed = infer(ctx, expr.t)
    val ty = typed.ty.get
    val st = expr.to
    WF.check(ctx, st)
    ctx.constraints.assertStLeq(ty.stage, st)
    val target = ty.base match
      case TInt | TBool | TUnit => ty.at(st)
      case TFun(arg, ret, effect) =>
        ctx.constraints.assertStLeq(st, arg.stage)
        ctx.constraints.assertStLeq(st, ret.stage)
        TFun(arg, ret, scase(st, effect, scase(ty.stage, Sta, effect))).at(st)
      case _ => fail(s"cannot lift type $ty to $st")
    ELift(typed, st).withType(target, scase(st, typed.effect, scase(ty.stage, Dyn, typed.effect)))

  protected def inferLet(ctx: Ctx, expr: ELet): Expr =
    val rhs = infer(ctx, expr.rhs)
    val body = infer(ctx + (expr.x -> rhs.ty.get), expr.body)
    ELet(expr.x, rhs, body).withType(body.ty.get, rhs.effect | body.effect)

  protected def inferLetRec(ctx: Ctx, expr: ELetRec): Expr =
    val st = expr.st.getOrElse(fail("core recursive bindings require an explicit stage"))
    WF.check(ctx, st)
    val recTy = expr.rhs.ty.getOrElse(expr.rhs match
      case EAscribe(_, ty) => ty
      case ELam(_, Some(arg), _, Some(ret)) => TFun(arg, ret)
      case _ => fail(s"core recursive binding `${expr.f}` needs a type annotation"))
    WF.check(ctx, recTy)
    assert(ctx.constraints.implyStEq(recTy.stage, st), s"letrec stage $st does not match recursive type $recTy")
    recTy.base match
      case _: TFun | _: TForallSt => ()
      case _ => fail(s"letrec requires a function or stage-polymorphic type, found $recTy")
    val recursive = ctx + (expr.f -> recTy)
    val rhs = check(recursive, expr.rhs, recTy)
    val body = infer(recursive, expr.body)
    ELetRec(expr.f, rhs, body, Some(st)).withType(body.ty.get, rhs.effect | body.effect | st)

  protected def inferCond(ctx: Ctx, expr: ECond): Expr =
    val st = expr.st.getOrElse(fail("core conditionals require an explicit stage"))
    WF.check(ctx, st)
    val cond = check(ctx, expr.e1, TBool.at(st))
    val thn = infer(ctx, expr.e2)
    val els = check(ctx, expr.e3, thn.ty.get)
    ctx.constraints.assertStLeq(st, thn.ty.get.stage)
    ECond(cond, thn, els, Some(st)).withType(thn.ty.get,
      scase(st, cond.effect | thn.effect | els.effect, Dyn))

  protected def inferBin(ctx: Ctx, expr: EBinOp): Expr =
    val st = expr.st.getOrElse(fail("core binary operations require an explicit stage"))
    WF.check(ctx, st)
    val (arg, ret) = inferBinOp(expr.op, st)
    val left = check(ctx, expr.e1, arg)
    val right = check(ctx, expr.e2, arg)
    EBinOp(expr.op, left, right, Some(st)).withType(ret, left.effect | right.effect | st)

  protected def inferUnary(ctx: Ctx, expr: EUnaryOp): Expr =
    val st = expr.st.getOrElse(fail("core unary operations require an explicit stage"))
    WF.check(ctx, st)
    val (arg, ret) = inferUnaryOp(expr.op, st)
    val typed = check(ctx, expr.e, arg)
    EUnaryOp(expr.op, typed, Some(st)).withType(ret, typed.effect | st)

  protected def inferAlloc(ctx: Ctx, expr: EAlloc): Expr =
    val st = expr.st.getOrElse(fail("core allocations require an explicit stage"))
    WF.check(ctx, st)
    val typed = infer(ctx, expr.e)
    ctx.constraints.assertStLeq(st, typed.ty.get.stage)
    EAlloc(typed, Some(st)).withType(TRef(typed.ty.get).at(st), typed.effect | st)

  protected def inferDeref(ctx: Ctx, expr: EDeref): Expr =
    val st = expr.st.getOrElse(fail("core dereferences require an explicit stage"))
    WF.check(ctx, st)
    val typed = infer(ctx, expr.e)
    val ty = typed.ty.get
    assert(ctx.constraints.implyStEq(ty.stage, st), s"reference stage ${ty.stage} does not match dereference stage $st")
    ty.base match
      case TRef(elem) => EDeref(typed, Some(st)).withType(elem, typed.effect | st)
      case _ => fail(s"`!` expects a reference, found $ty")

  protected def inferAssign(ctx: Ctx, expr: EAssign): Expr =
    val st = expr.st.getOrElse(fail("core assignments require an explicit stage"))
    WF.check(ctx, st)
    val typed = infer(ctx, expr.e1)
    val ty = typed.ty.get
    assert(ctx.constraints.implyStEq(ty.stage, st), s"reference stage ${ty.stage} does not match assignment stage $st")
    ty.base match
      case TRef(elem) =>
        val rhs = check(ctx, expr.e2, elem)
        EAssign(typed, rhs, Some(st)).withType(TUnit.at(st), typed.effect | rhs.effect | st)
      case _ => fail(s"`:=` expects a reference on the left, found $ty")

  protected def inferAscribe(ctx: Ctx, expr: EAscribe): Expr =
    WF.check(ctx, expr.asTy)
    val typed = check(ctx, expr.e, expr.asTy)
    EAscribe(typed, expr.asTy).withType(expr.asTy, typed.effect)

object Elaboration extends CoreTyping:
  override def infer(expr: Expr): Expr =
    Counter.reset()
    super.infer(expr)

  override def check(expr: Expr, expected: Type): Expr =
    Counter.reset()
    super.check(expr, expected)

  override protected def check(ctx: Ctx, expr: Expr, expected: Type): Expr =
    coerce(ctx, infer(ctx, expr), expected)

  override protected def inferLam(ctx: Ctx, expr: ELam): Expr =
    expr match
      case ELam(x, Some(arg), body, retTy) =>
        WF.check(ctx, arg)
        val typed = retTy match
          case Some(ret) =>
            WF.check(ctx, ret)
            check(ctx + (x -> arg), body, ret)
          case None => infer(ctx + (x -> arg), body)
        ELam(x, Some(arg), typed, typed.ty).withType(TFun(arg, typed.ty.get, typed.effect))
      case _ => fail("cannot infer a lambda without a parameter type")

  override protected def inferApp(ctx: Ctx, expr: EApp): Expr =
    expr.st match
      case Some(_) => super.inferApp(ctx, expr)
      case None =>
        val typed = infer(ctx, expr.e1)
        typed.ty.get.base match
          case TFun(arg, ret, effect) =>
            val argument = check(ctx, expr.e2, arg)
            EApp(typed, argument, Some(typed.ty.get.stage)).withType(ret,
              typed.effect | argument.effect | effect | typed.ty.get.stage)
          case _ => fail(s"expected a function, found ${typed.ty.get}")

  override protected def inferLift(ctx: Ctx, expr: ELift): Expr =
    WF.check(ctx, expr.to)
    coerceStage(ctx, infer(ctx, expr.t), expr.to)

  override protected def inferLet(ctx: Ctx, expr: ELet): Expr =
    val rhs = infer(ctx, expr.rhs)
    val bodyCtx = ctx + (expr.x -> rhs.ty.get)
    val body = infer(bodyCtx, expr.body)
    val resultTy = body.ty.get.at(rhs.ty.get.stage)
    val converted = coerce(bodyCtx, body, resultTy)
    ELet(expr.x, rhs, converted).withType(resultTy, rhs.effect | converted.effect)

  override protected def inferLetRec(ctx: Ctx, expr: ELetRec): Expr =
    expr.rhs match
      case EAscribe(rhs, ty) =>
        WF.check(ctx, ty)
        val st = ty.stage
        expr.st.foreach(s =>
          WF.check(ctx, s)
          assert(ctx.constraints.implyStEq(s, st), s"letrec stage $s does not match recursive type $ty"))
        val recursive = ctx + (expr.f -> ty)
        val delayed = (rhs, ty.base) match
          case (_, TFun(arg, ret, effect)) =>
            val typed = check(recursive, rhs, ty)
            val x = Counter.fresh
            val call = EApp(typed, EVar(x).withType(arg), Some(st)).withType(ret, typed.effect | effect | st)
            ctx.constraints.assertStLeq(scase(st, call.effect, Sta), effect)
            val castEffect = call.effect | effect
            val body = EEffCast(call, castEffect).withType(ret, castEffect)
            val lam = ELam(x, Some(arg), body, Some(ret)).withType(TFun(arg, ret, body.effect))
            val lifted = if ctx.constraints.implyStEq(st, Sta) then lam
              else ELift(lam, st).withType(ty, st)
            lifted.withType(ty)
          case (_, TForallSt(s, inner, constraints, effect)) =>
            val typed = check(recursive, rhs, ty)
            val fresh = Counter.fresh
            val stage = SVar(fresh)
            val innerCtx = recursive + (fresh, Subst.constraints(constraints, s, stage))
            val targetEffect = Stage.substitute(effect, s, stage)
            val call = ESApp(typed, stage).withType(Subst.ty(inner, s, stage), typed.effect | targetEffect)
            innerCtx.constraints.assertStLeq(call.effect, targetEffect)
            val body = EEffCast(call, targetEffect).withType(call.ty.get, targetEffect)
            ESLam(fresh, body, Subst.constraints(constraints, s, stage)).withType(ty)
          case _ => fail(s"letrec requires a function or stage-polymorphic type, found $ty")
        val body = infer(recursive, expr.body)
        val resultTy = body.ty.get.at(st)
        val converted = coerce(recursive, body, resultTy)
        ELetRec(expr.f, delayed, converted, Some(st)).withType(resultTy, delayed.effect | converted.effect | st)
      case _ => fail(s"recursive `letrec` binding `${expr.f}` needs a type annotation or an annotated function header")

  override protected def inferCond(ctx: Ctx, expr: ECond): Expr =
    val cond = expr.st match
      case Some(st) =>
        WF.check(ctx, st)
        check(ctx, expr.e1, TBool.at(st))
      case None => infer(ctx, expr.e1)
    assert(cond.ty.get.base == TBool, s"expected a Boolean condition, found ${cond.ty.get}")
    val thn = infer(ctx, expr.e2)
    val els = infer(ctx, expr.e3)
    assert(ctx.constraints.implyTyEq(thn.ty.get.at(Sta), els.ty.get.at(Sta)),
      s"conditional branches have different base types: ${thn.ty.get} and ${els.ty.get}")
    val stages = List(cond.ty.get.stage, thn.ty.get.stage, els.ty.get.stage)
    val stage = stages.find(candidate => stages.forall(source => ctx.constraints.implyStLeq(source, candidate)))
      .getOrElse(fail(s"cannot infer a maximum stage for ${stages.mkString(", ")}"))
    val resultTy = thn.ty.get.at(stage)
    val left = coerce(ctx, thn, resultTy)
    val right = coerce(ctx, els, resultTy)
    ECond(cond, left, right, Some(cond.ty.get.stage)).withType(resultTy,
      cond.effect | left.effect | right.effect | cond.ty.get.stage)

  override protected def inferBin(ctx: Ctx, expr: EBinOp): Expr =
    expr.st match
      case Some(_) => super.inferBin(ctx, expr)
      case None =>
        val left = infer(ctx, expr.e1)
        val right = infer(ctx, expr.e2)
        val stages = List(left.ty.get.stage, right.ty.get.stage)
        val st = stages.find(candidate => stages.forall(source => ctx.constraints.implyStLeq(source, candidate)))
          .getOrElse(fail(s"cannot infer a maximum stage for ${stages.mkString(", ")}"))
        val (arg, ret) = inferBinOp(expr.op, st)
        val l = coerce(ctx, left, arg)
        val r = coerce(ctx, right, arg)
        EBinOp(expr.op, l, r, Some(st)).withType(ret, l.effect | r.effect | st)

  override protected def inferUnary(ctx: Ctx, expr: EUnaryOp): Expr =
    expr.st match
      case Some(_) => super.inferUnary(ctx, expr)
      case None =>
        val typed = infer(ctx, expr.e)
        val (arg, ret) = inferUnaryOp(expr.op, typed.ty.get.stage)
        val operand = coerce(ctx, typed, arg)
        EUnaryOp(expr.op, operand, Some(arg.stage)).withType(ret, operand.effect | arg.stage)

  override protected def inferAlloc(ctx: Ctx, expr: EAlloc): Expr =
    super.inferAlloc(ctx, EAlloc(expr.e, Some(expr.st.getOrElse(Sta))))

  override protected def inferDeref(ctx: Ctx, expr: EDeref): Expr =
    super.inferDeref(ctx, EDeref(expr.e, Some(expr.st.getOrElse(Sta))))

  override protected def inferAssign(ctx: Ctx, expr: EAssign): Expr =
    super.inferAssign(ctx, EAssign(expr.e1, expr.e2, Some(expr.st.getOrElse(Sta))))

  override protected def inferAscribe(ctx: Ctx, expr: EAscribe): Expr =
    WF.check(ctx, expr.asTy)
    check(ctx, expr.e, expr.asTy)

  private def coerceStage(ctx: Ctx, expr: Expr, stage: Stage): Expr =
    val from = expr.ty.get
    if ctx.constraints.implyStEq(from.stage, stage) then expr
    else
      ctx.constraints.assertStLeq(from.stage, stage)
      from.base match
        case TInt | TBool | TUnit =>
          ELift(expr, stage).withType(from.at(stage),
            expr.effect | scase(stage, Sta, scase(from.stage, Dyn, Sta)))
        case TFun(arg, ret, effect) =>
          ctx.constraints.assertStLeq(stage, arg.stage)
          val f = Counter.fresh
          val x = Counter.fresh
          val inner = ctx + (f -> from) + (x -> arg)
          val call = EApp(EVar(f).withType(from), EVar(x).withType(arg), Some(from.stage)).withType(ret, effect | from.stage)
          val body = coerceStage(inner, call, stage | ret.stage)
          val bodyEffect = body.effect
          val latent = scase(stage, bodyEffect, Sta)
          val target = TFun(arg, body.ty.get, latent).at(stage)
          val lam = ELam(x, Some(arg), body, body.ty).withType(TFun(arg, body.ty.get, bodyEffect))
          val lifted = ELift(lam, stage).withType(target, stage)
          ELet(f, expr, lifted).withType(target, expr.effect | stage)
        case _ => fail(s"cannot promote type $from to $stage")

  private def coerce(ctx: Ctx, expr: Expr, expected: Type): Expr =
    val from = expr.ty.get
    if ctx.constraints.implyTyEq(from, expected) then expr.withType(expected)
    else (from.base, expected.base) match
      case (TInt, TInt) | (TBool, TBool) | (TUnit, TUnit) =>
        coerceStage(ctx, expr, expected.stage).withType(expected)
      case (TFun(fromArg, fromRet, fromEffect), TFun(toArg, toRet, toEffect)) =>
        ctx.constraints.assertStLeq(from.stage, expected.stage)
        ctx.constraints.assertStLeq(expected.stage, toArg.stage)
        ctx.constraints.assertStLeq(expected.stage, toRet.stage)
        val f = Counter.fresh
        val x = Counter.fresh
        val inner = ctx + (f -> from) + (x -> toArg)
        val arg = coerce(inner, EVar(x).withType(toArg), fromArg)
        val call = EApp(EVar(f).withType(from), arg, Some(from.stage)).withType(fromRet, arg.effect | fromEffect | from.stage)
        val body = coerce(inner, call, toRet)
        val bodyEffect = body.effect
        ctx.constraints.assertStLeq(scase(expected.stage, bodyEffect, Sta), toEffect)
        val castEffect = bodyEffect | toEffect
        val cast = EEffCast(body, castEffect).withType(toRet, castEffect)
        val lam = ELam(x, Some(toArg), cast, Some(toRet)).withType(TFun(toArg, toRet, castEffect))
        val lifted = ELift(lam, expected.stage).withType(expected, expected.stage)
        ELet(f, expr, lifted).withType(expected, expr.effect | expected.stage)
      case (TForallSt(s, body, constraints, effect), TForallSt(t, target, targetCs, targetEffect)) =>
        val f = Counter.fresh
        val fresh = Counter.fresh
        val stage = SVar(fresh)
        val cs = Subst.constraints(targetCs, t, stage)
        val inner = ctx + (f -> from) + (fresh, cs)
        Subst.constraints(constraints, s, stage).foreach(c => inner.constraints.assertStLeq(c.lower, c.upper))
        val sourceEffect = Stage.substitute(effect, s, stage)
        val expectedEffect = Stage.substitute(targetEffect, t, stage)
        val call = ESApp(EVar(f).withType(from), stage).withType(Subst.ty(body, s, stage), sourceEffect)
        val converted = coerce(inner, call, Subst.ty(target, t, stage))
        inner.constraints.assertStLeq(converted.effect, expectedEffect)
        val cast = EEffCast(converted, expectedEffect).withType(converted.ty.get, expectedEffect)
        val lam = ESLam(fresh, cast, cs).withType(TForallSt(fresh, cast.ty.get, cs, expectedEffect))
        ELet(f, expr, lam).withType(expected, expr.effect | Sta)
      case _ => fail(s"cannot coerce type $from to $expected")

private object Subst:
  def constraints(cs: List[StageConstraint], from: String, to: Stage): List[StageConstraint] =
    def subst(st: Stage): Stage = Stage.substitute(st, from, to)
    cs.map(c => StageConstraint(subst(c.lower), subst(c.upper)))

  def expr(e: Expr, from: String, to: Stage): Expr =
    def stage(st: Stage): Stage = Stage.substitute(st, from, to)
    def expr(t: Expr): Expr = Subst.expr(t, from, to)
    def ty(t: Type): Type = Subst.ty(t, from, to)
    val result = e match
      case EUnit | ENum(_) | EBool(_) | EVar(_) | ELoc(_) => e
      case ESLam(s, _, _) if s == from => return e
      case ESLam(s, body, cs) => ESLam(s, expr(body), constraints(cs, from, to))
      case ESApp(t, s) => ESApp(expr(t), stage(s))
      case ELam(x, arg, body, ret) => ELam(x, arg.map(ty), expr(body), ret.map(ty))
      case EBNLam(x, arg, body, ret) => EBNLam(x, arg.map(ty), expr(body), ret.map(ty))
      case EApp(a, b, st) => EApp(expr(a), expr(b), st.map(stage))
      case ELift(t, st) => ELift(expr(t), stage(st))
      case ERun(t) => ERun(expr(t))
      case ELet(x, rhs, body) => ELet(x, expr(rhs), expr(body))
      case ELetRec(x, rhs, body, st) => ELetRec(x, expr(rhs), expr(body), st.map(stage))
      case ECond(c, a, b, st) => ECond(expr(c), expr(a), expr(b), st.map(stage))
      case EBinOp(op, a, b, st) => EBinOp(op, expr(a), expr(b), st.map(stage))
      case EUnaryOp(op, t, st) => EUnaryOp(op, expr(t), st.map(stage))
      case EAlloc(t, st) => EAlloc(expr(t), st.map(stage))
      case EDeref(t, st) => EDeref(expr(t), st.map(stage))
      case EAssign(a, b, st) => EAssign(expr(a), expr(b), st.map(stage))
      case EAscribe(t, tpe) => EAscribe(expr(t), ty(tpe))
      case EEffCast(t, eff) => EEffCast(expr(t), stage(eff))
      case EIsApp(t) => EIsApp(expr(t))
      case ECBNApp(a, b) => ECBNApp(expr(a), expr(b))
    e.ty.foreach(t => result.withType(ty(t), stage(e.effect)))
    result

  def ty(tpe: Type, from: String, to: Stage): Type =
    tpe match
      case TUnit | TInt | TBool => tpe
      case TAt(t, st) => TAt(ty(t, from, to), Stage.substitute(st, from, to))
      case TFun(arg, ret, eff) => TFun(ty(arg, from, to), ty(ret, from, to), Stage.substitute(eff, from, to))
      case TRef(t) => TRef(ty(t, from, to))
      case TArr(t) => TArr(ty(t, from, to))
      case TForallSt(s, _, _, _) if s == from => tpe
      case TForallSt(s, t, cs, eff) if Stage.variables(to)(s) =>
        val fresh = Counter.fresh
        val renamed = TForallSt(fresh, ty(t, s, SVar(fresh)), constraints(cs, s, SVar(fresh)), Stage.substitute(eff, s, SVar(fresh)))
        ty(renamed, from, to)
      case TForallSt(s, t, cs, eff) => TForallSt(s, ty(t, from, to), constraints(cs, from, to), Stage.substitute(eff, from, to))

private def freshenStageBinder(lam: ESLam): Expr =
  val fresh = Counter.fresh
  ESLam(fresh, Subst.expr(lam.body, lam.s, SVar(fresh)),
    Subst.constraints(lam.constraints, lam.s, SVar(fresh)))

private def inferBinOp(op: String, st: Stage): (Type, Type) =
  op match
    case "+" | "-" | "*" | "/" =>
      (TInt.at(st), TInt.at(st))
    case "<=" | ">=" | "<" | ">" | "==" | "!=" =>
      (TInt.at(st), TBool.at(st))
    case _ => fail(s"unsupported binary operator `$op`")

private def inferUnaryOp(op: String, st: Stage): (Type, Type) =
  op match
    case "-" => (TInt.at(st), TInt.at(st))
    case _ => fail(s"unsupported unary operator `$op`")

private def fail(message: String): Nothing =
  throw TypeException(message)

private def assert(cond: Boolean, message: => String): Unit =
  if (!cond) then throw TypeException(message)
