package instar.typing

import instar.Config.Mode
import instar.syntax.*
import Expr.*
import Stage.*
import StageConstraints.*
import Type.*

object Counter:
  var count: Int = 0
  def reset(): Unit = count = 0
  def fresh: String =
    val c = count
    count += 1
    s"$$s$c"

class TypeException(message: String) extends RuntimeException(message)

case class Ctx(
  env: Map[String, Type] = Map(),
  stEnv: Map[String, Set[StageConstraint]] = Map(),
  tyEnv: List[String] = Nil,
  tyDefs: List[(name: String, params: List[String], ctors: List[Constructor])] = Nil,
):
  def +(xt: (String, Type)): Ctx = copy(env = env + xt)
  def +(s: String, cs: List[StageConstraint]): Ctx =
    assert(!containsStVar(s), s"stage variable `$s` is already bound")
    val extended = copy(stEnv = stEnv + (s -> cs.toSet))
    cs.foreach { c => WF(extended, c.lower); WF(extended, c.upper) }
    extended
  def +(typeVar: String): Ctx = copy(tyEnv = typeVar :: tyEnv)
  def +(name: String, params: List[String], ctors: List[Constructor]): Ctx =
    assert(!tyDefs.exists(_.name == name), s"data type `$name` is already bound")
    assert(params.distinct.size == params.size, s"duplicate parameters in data type `$name`")
    assert(ctors.map(_.name).distinct.size == ctors.size, s"duplicate constructors in data type `$name`")
    copy(tyDefs = (name = name, params = params, ctors = ctors) :: tyDefs)
  def constraints: List[StageConstraint] = stEnv.valuesIterator.flatten.toSet.toList
  def containsVar(x: String): Boolean = env.contains(x)
  def containsStVar(s: String): Boolean = stEnv.contains(s)
  def apply(x: String): Type = env(x)

object WF:
  def apply(ctx: Ctx, st: Stage, effect: Boolean = false): Unit =
    st match
      case SNum(1) | SNum(2) => ()
      case SNum(n) => fail(s"unsupported stage $n; expected 1 or 2")
      case SVar(s) => assert(ctx.containsStVar(s), s"unbound stage variable `$s`")
      case SJoin(a, b) if effect =>
        WF(ctx, a, true)
        WF(ctx, b, true)
      case SCase(c, a, b) if effect =>
        WF(ctx, c)
        WF(ctx, a, true)
        WF(ctx, b, true)
      case _ => fail("stages must be 1, 2, or a variable")

  def apply(ctx: Ctx, ty: Type): Unit =
    val st = ty.stage
    WF(ctx, st)
    ty.base match
      case TInt | TFloat | TBool | TUnit => ()
      case TFun(arg, ret, effect) =>
        WF(ctx, arg)
        WF(ctx, ret)
        WF(ctx, effect, true)
        ctx.constraints.assertStLeq(st, arg.stage)
        ctx.constraints.assertStLeq(st, ret.stage)
        assert((StageConstraint(Dyn, st) :: ctx.constraints).implyStEq(effect, Pure),
          "a stage-2 function must have a pure latent effect")
      case TRef(inner) =>
        WF(ctx, inner)
        ctx.constraints.assertStLeq(st, inner.stage)
      case TArr(elem) =>
        WF(ctx, elem)
        ctx.constraints.assertStLeq(st, elem.stage)
      case TForallSt(s, body, constraints, effect) =>
        assert(ctx.constraints.implyStEq(st, Sta), "stage abstractions must be at stage 1")
        if ctx.containsStVar(s) then
          val fresh = Counter.fresh
          val inner = ctx + (fresh, Subst.constraints(constraints, s, SVar(fresh)))
          WF(inner, Subst.ty(body, s, SVar(fresh)))
          WF(inner, Stage.substitute(effect, s, SVar(fresh)), true)
        else
          val inner = ctx + (s, constraints)
          WF(inner, body)
          WF(inner, effect, true)
      case TVar(typeVar) => assert(ctx.tyEnv.contains(typeVar), s"unbound type variable `$typeVar`")
      case TForallTy(typeVar, body, effect) =>
        assert(ctx.constraints.implyStEq(st, Sta), "type abstractions must be at stage 1")
        WF(ctx + typeVar, body)
        WF(ctx, effect, true)
      case TCon(name, args) =>
        assert(ctx.constraints.implyStEq(st, Sta), "ADTs are available only at stage 1")
        val params = ctx.tyDefs.find(_.name == name).getOrElse(fail(s"unknown data type `$name`")).params
        assert(params.size == args.size, s"data type `$name` expects ${params.size} arguments")
        params.zip(args).foreach {
          case (param, arg: Stage) if param.head.isLower => WF(ctx, arg)
          case (param, arg: Type) if param.head.isUpper => WF(ctx, arg)
          case (param, _) => fail(s"wrong kind of argument for `$param` in `$name`")
        }
      case TExistsTy(typeVar, body) =>
        assert(ctx.constraints.implyStEq(st, Sta), "existential packages must be at stage 1")
        WF(ctx + typeVar, body)
      case TAt(_, _) => fail("unexpected outer type annotation")

def elaborate(expr: Expr): Expr = new TypeChecker(Mode.Elab).inferProgram(expr)

def typeCheck(expr: Expr): Expr = new TypeChecker(Mode.Core).inferProgram(expr)

class TypeChecker(mode: Mode):
  def inferProgram(expr: Expr): Expr =
    Counter.reset()
    val typed = infer(Ctx(), expr)
    assert(Nil.implyStLeq(typed.effect, typed.ty.get.stage),
      "top-level result stage is incompatible with the inferred effect")
    typed

  def infer(ctx: Ctx, expr: Expr): Expr =
    expr match
      case EUnit => EUnit.withType(TUnit, Pure)
      case ENum(i) => ENum(i).withType(TInt)
      case EFloat(d) => EFloat(d).withType(TFloat)
      case EBool(b) => EBool(b).withType(TBool)
      case EVar(x) =>
        assert(ctx.containsVar(x), s"unbound variable `$x`")
        EVar(x).withType(ctx(x))
      case ELet(x, rhs, body) =>
        val typedRhs = infer(ctx, rhs)
        val typedBody = infer(ctx + (x -> typedRhs.ty.get), body)
        ELet(x, typedRhs, typedBody).withType(typedBody.ty.get, typedRhs.effect | typedBody.effect)
      case lam: ESLam =>
        val ESLam(s, body, constraints) = freshenStageBinder(lam)
        val typed = infer(ctx + (s, constraints), body)
        ESLam(s, typed, constraints).withType(TForallSt(s, typed.ty.get, constraints, typed.effect))
      case ESApp(e, st) =>
        WF(ctx, st)
        val typed = infer(ctx, e)
        ctx.constraints.assertStLeq(typed.ty.get.stage, Sta)
        typed.ty.get.base match
          case TForallSt(s, body, constraints, effect) =>
            Subst.constraints(constraints, s, st).foreach(c => ctx.constraints.assertStLeq(c.lower, c.upper))
            ESApp(typed, st).withType(Subst.ty(body, s, st),
              typed.effect | Stage.substitute(effect, s, st))
          case other => fail(s"expected a stage-polymorphic type, found $other")
      case ERun(e) =>
        val typed = infer(Ctx(), e)
        assert(Nil.implyStEq(typed.ty.get.stage, Dyn), s"`run` expects stage 2, found ${typed.ty.get}")
        ERun(typed).withType(typed.ty.get.erase)
      case EPack(_, _) => fail("pack requires an expected existential type")
      case EUnpack(typeVar, x, packed, body) =>
        val typedPackage = infer(ctx, packed)
        val packageTy = typedPackage.ty.get
        packageTy.base match
          case TExistsTy(hidden, payloadTy) =>
            ctx.constraints.assertStLeq(packageTy.stage, Sta)
            val fresh = Counter.fresh
            val openedTy = Subst.ty(payloadTy, hidden, TVar(fresh))
            val inner = (ctx + fresh) + (x -> openedTy)
            val typedBody = infer(inner, Subst.expr(body, typeVar, TVar(fresh)))
            val resultTy = typedBody.ty.get
            WF(ctx, resultTy)
            EUnpack(fresh, x, typedPackage, typedBody).withType(resultTy, typedPackage.effect | typedBody.effect)
          case _ => fail(s"unpack expects an existential type, found $packageTy")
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
        WF(ctx, arg)
        val typed = retTy match
          case Some(ret) =>
            WF(ctx, ret)
            check(ctx + (x -> arg), body, ret)
          case None => infer(ctx + (x -> arg), body)
        EBNLam(x, Some(arg), typed, typed.ty).withType(TFun(arg, typed.ty.get, typed.effect))
      case EBNLam(_, None, _, _) => fail("cannot infer a by-name lambda without a parameter type")
      case ELam(x, Some(arg), body, retTy) =>
        WF(ctx, arg)
        val typed = retTy match
          case Some(ret) =>
            WF(ctx, ret)
            check(ctx + (x -> arg), body, ret)
          case None => infer(ctx + (x -> arg), body)
        val resultAnn = mode match
          case Mode.Core => retTy
          case Mode.Elab => typed.ty
        ELam(x, Some(arg), typed, resultAnn).withType(TFun(arg, typed.ty.get, typed.effect))
      case ELam(_, None, _, _) if mode == Mode.Core =>
        fail("cannot infer a core lambda without a parameter type")
      case ELam(_, None, _, _) =>
        fail("cannot infer a lambda without a parameter type")
      case EApp(fn, argExpr, None) if mode == Mode.Elab =>
        val typed = infer(ctx, fn)
        typed.ty.get.base match
          case TFun(arg, ret, effect) =>
            val argument = check(ctx, argExpr, arg)
            EApp(typed, argument, Some(typed.ty.get.stage)).withType(ret,
              typed.effect | argument.effect | effect | typed.ty.get.stage)
          case _ => fail(s"expected a function, found ${typed.ty.get}")
      case EApp(fn, argExpr, Some(st)) =>
        WF(ctx, st)
        val typedFun = infer(ctx, fn)
        val funTy = typedFun.ty.get
        assert(ctx.constraints.implyStEq(funTy.stage, st),
          s"function stage ${funTy.stage} does not match application stage $st")
        funTy.base match
          case TFun(arg, ret, effect) =>
            val typedArg = check(ctx, argExpr, arg)
            EApp(typedFun, typedArg, Some(st)).withType(ret, typedFun.effect | typedArg.effect | effect | st)
          case _ => fail(s"expected a function, found $funTy")
      case EApp(_, _, None) =>
        fail("core applications require an explicit stage")
      case EBinOp(_, _, _, None) if mode == Mode.Core =>
        fail("core binary operations require an explicit stage")
      case EBinOp(op, lhs, rhs, stage) =>
        stage.foreach(st => WF(ctx, st))
        val typed = infer(ctx, lhs)
        val st = stage.getOrElse(typed.ty.get.stage)
        val base = typed.ty.get.base
        assert(base == TInt || base == TFloat, s"`$op` expects Int or Float operands, found $base")
        val arg = base.at(st)
        val ret = op match
          case "+" | "-" | "*" | "/" => arg
          case "<=" | ">=" | "<" | ">" | "==" | "!=" => TBool.at(st)
          case _ => fail(s"unsupported binary operator `$op`")
        val left = mode match
          case Mode.Elab => coerce(ctx, typed, arg)
          case Mode.Core =>
            assert(ctx.constraints.implyTyEq(typed.ty.get, arg), s"expected $arg, found ${typed.ty.get}")
            typed
        val right = check(ctx, rhs, arg)
        EBinOp(op, left, right, Some(st)).withType(ret, left.effect | right.effect | st)
      case EUnaryOp(_, _, None) if mode == Mode.Core =>
        fail("core unary operations require an explicit stage")
      case EUnaryOp(op, operandExpr, stage) =>
        stage.foreach(st => WF(ctx, st))
        val typed = infer(ctx, operandExpr)
        val st = stage.getOrElse(typed.ty.get.stage)
        val (arg, ret) = op match
          case "-" =>
            val base = typed.ty.get.base
            assert(base == TInt || base == TFloat, s"unary minus expects Int or Float, found $base")
            val numeric = base.at(st)
            (numeric, numeric)
          case "toFloat" => (TInt.at(st), TFloat.at(st))
          case _ => fail(s"unsupported unary operator `$op`")
        val operand = mode match
          case Mode.Elab => coerce(ctx, typed, arg)
          case Mode.Core =>
            assert(ctx.constraints.implyTyEq(typed.ty.get, arg), s"expected $arg, found ${typed.ty.get}")
            typed
        EUnaryOp(op, operand, Some(st)).withType(ret, operand.effect | st)
      case ELift(operand, st) =>
        val typed = infer(ctx, operand)
        val ty = typed.ty.get
        WF(ctx, st)
        ctx.constraints.assertStLeq(ty.stage, st)
        val targetTy = ty.base match
          case TInt | TFloat | TBool | TUnit => ty.at(st)
          case TFun(arg, ret, effect) =>
            ctx.constraints.assertStLeq(st, arg.stage)
            ctx.constraints.assertStLeq(st, ret.stage)
            TFun(arg, ret, st ? (effect, Pure)).at(st)
          case _ => fail(s"cannot lift type $ty to $st")
        val lifted = ELift(typed, st).withType(targetTy, st ? (typed.effect, ty.stage ? (CodeGen, typed.effect)))
        mode match
          case Mode.Core => lifted
          case Mode.Elab => if ctx.constraints.implyTyEq(ty, targetTy) then typed else lifted
      case ELetRec(f, rhsExpr, inExpr, None) if mode == Mode.Elab =>
        rhsExpr match
          case EAscribe(rhs, ty) =>
            WF(ctx, ty)
            assert(ctx.constraints.implyStEq(ty.stage, Sta), "surface recursion must be at stage 1")
            val recursive = ctx + (f -> ty)
            val delayed = (rhs, ty.base) match
              case (ELam(x, Some(argAnn), body, retAnn), TFun(arg, ret, effect)) =>
                WF(ctx, argAnn)
                assert(ctx.constraints.implyTyEq(argAnn, arg), "recursive parameter type does not match its annotation")
                val inner = recursive + (x -> arg)
                val typed = retAnn match
                  case Some(annotation) =>
                    WF(ctx, annotation)
                    coerce(inner, check(inner, body, annotation), ret)
                  case None => check(inner, body, ret)
                ctx.constraints.assertStLeq(typed.effect, effect)
                ELam(x, Some(arg), typed.withType(ret, effect), Some(ret)).withType(ty)
              case (lam: ESLam, TForallSt(t, target, targetCs, effect)) =>
                val ESLam(s, body, constraints) = freshenStageBinder(lam)
                val cs = Subst.constraints(targetCs, t, SVar(s))
                assert(ctx.constraints.implyCsEq(constraints, cs), "recursive stage constraints do not match its annotation")
                val inner = recursive + (s, constraints)
                val ret = Subst.ty(target, t, SVar(s))
                val latent = Stage.substitute(effect, t, SVar(s))
                val typed = check(inner, body, ret)
                inner.constraints.assertStLeq(typed.effect, latent)
                ESLam(s, typed.withType(ret, latent), constraints).withType(ty)
              case _ => fail("surface recursion requires a function or stage abstraction")
            val body = infer(recursive, inExpr)
            ELetRec(f, delayed, body, Some(Sta)).withType(body.ty.get, body.effect)
          case _ => fail(s"recursive `letrec` binding `$f` needs a type annotation or an annotated function header")
      case ELetRec(f, rhsExpr, inExpr, Some(st)) =>
        WF(ctx, st)
        val rhsTy = rhsExpr.ty.getOrElse(rhsExpr match
          case EAscribe(_, ty) => ty
          case ELam(_, Some(arg), _, Some(ret)) => TFun(arg, ret)
          case _ => fail(s"core recursive binding `$f` needs a type annotation"))
        WF(ctx, rhsTy)
        assert(ctx.constraints.implyStEq(rhsTy.stage, st), s"letrec stage $st does not match recursive type $rhsTy")
        rhsTy.base match
          case _: TFun | _: TForallSt => ()
          case _ => fail(s"letrec requires a function or stage-polymorphic type, found $rhsTy")
        val recursive = ctx + (f -> rhsTy)
        val rhs = rhsExpr match
          case _: ELam | _: ESLam if mode == Mode.Core =>
            val typed = infer(recursive, rhsExpr)
            val actual = typed.ty.get
            val bounded = (actual.base, rhsTy.base) match
              case (TFun(arg, ret, effect), TFun(_, _, bound)) =>
                ctx.constraints.assertStLeq(effect, bound)
                TFun(arg, ret, bound).at(actual.stage)
              case (TForallSt(s, result, cs, effect), TForallSt(t, _, _, bound)) =>
                val bodyBound = Stage.substitute(bound, t, SVar(s))
                (ctx.constraints ++ cs).assertStLeq(effect, bodyBound)
                TForallSt(s, result, cs, bodyBound).at(actual.stage)
              case _ => actual
            assert(ctx.constraints.implyTyEq(bounded, rhsTy),
              s"type mismatch: found $actual, expected $rhsTy")
            typed.withType(rhsTy)
          case _ => check(recursive, rhsExpr, rhsTy)
        val body = infer(recursive, inExpr)
        ELetRec(f, rhs, body, Some(st)).withType(body.ty.get, rhs.effect | body.effect | st)
      case ELetRec(_, _, _, None) =>
        fail("core recursive bindings require an explicit stage")
      case ECond(condition, thenExpr, elseExpr, stage) if mode == Mode.Elab =>
        val cond = stage match
          case Some(st) =>
            WF(ctx, st)
            check(ctx, condition, TBool.at(st))
          case None => infer(ctx, condition)
        assert(cond.ty.get.base == TBool, s"expected a Boolean condition, found ${cond.ty.get}")
        val thn = infer(ctx, thenExpr)
        ctx.constraints.assertStLeq(cond.ty.get.stage, thn.ty.get.stage)
        val els = check(ctx, elseExpr, thn.ty.get)
        ECond(cond, thn, els, Some(cond.ty.get.stage)).withType(thn.ty.get,
          cond.effect | thn.effect | els.effect | cond.ty.get.stage)
      case ECond(condition, thenExpr, elseExpr, Some(st)) =>
        WF(ctx, st)
        val cond = check(ctx, condition, TBool.at(st))
        val thn = infer(ctx, thenExpr)
        val els = check(ctx, elseExpr, thn.ty.get)
        ctx.constraints.assertStLeq(st, thn.ty.get.stage)
        ECond(cond, thn, els, Some(st)).withType(thn.ty.get,
          st ? (cond.effect | thn.effect | els.effect, CodeGen))
      case ECond(_, _, _, None) =>
        fail("core conditionals require an explicit stage")
      case EAlloc(_, None) if mode == Mode.Core =>
        fail("core allocations require an explicit stage")
      case EAlloc(operand, stage) =>
        val st = stage.getOrElse(Sta)
        WF(ctx, st)
        val typed = infer(ctx, operand)
        ctx.constraints.assertStLeq(st, typed.ty.get.stage)
        EAlloc(typed, Some(st)).withType(TRef(typed.ty.get).at(st), typed.effect | st)
      case EDeref(_, None) if mode == Mode.Core =>
        fail("core dereferences require an explicit stage")
      case EDeref(operand, stage) =>
        val st = stage.getOrElse(Sta)
        WF(ctx, st)
        val typed = infer(ctx, operand)
        val ty = typed.ty.get
        assert(ctx.constraints.implyStEq(ty.stage, st), s"reference stage ${ty.stage} does not match dereference stage $st")
        ty.base match
          case TRef(elem) => EDeref(typed, Some(st)).withType(elem, typed.effect | st)
          case _ => fail(s"`!` expects a reference, found $ty")
      case EAssign(_, _, None) if mode == Mode.Core =>
        fail("core assignments require an explicit stage")
      case EAssign(ref, value, stage) =>
        val st = stage.getOrElse(Sta)
        WF(ctx, st)
        val typed = infer(ctx, ref)
        val ty = typed.ty.get
        assert(ctx.constraints.implyStEq(ty.stage, st), s"reference stage ${ty.stage} does not match assignment stage $st")
        ty.base match
          case TRef(elem) =>
            val rhs = check(ctx, value, elem)
            EAssign(typed, rhs, Some(st)).withType(TUnit.at(st), typed.effect | rhs.effect | st)
          case _ => fail(s"`:=` expects a reference on the left, found $ty")
      case EArrAlloc(_, _, None) | EArrGet(_, _, None) | EArrSet(_, _, _, None) | EArrLen(_, None)
          if mode == Mode.Core =>
        fail("core array operations require an explicit stage")
      case EArrAlloc(size, init, stage) =>
        val length = stage match
          case Some(st) =>
            WF(ctx, st)
            check(ctx, size, TInt.at(st))
          case None => infer(ctx, size)
        val st = stage.getOrElse(length.ty.get.stage)
        assert(length.ty.get.base == TInt, s"array size must be an integer, found ${length.ty.get}")
        val value = infer(ctx, init)
        ctx.constraints.assertStLeq(st, value.ty.get.stage)
        EArrAlloc(length, value, Some(st)).withType(TArr(value.ty.get).at(st), length.effect | value.effect | st)
      case EArrGet(array, index, stage) =>
        val a = infer(ctx, array)
        val ty = a.ty.get
        val st = stage.getOrElse(ty.stage)
        WF(ctx, st)
        assert(ctx.constraints.implyStEq(st, ty.stage), s"array stage ${ty.stage} does not match get stage $st")
        ty.base match
          case TArr(elem) =>
            val i = check(ctx, index, TInt.at(st))
            EArrGet(a, i, Some(st)).withType(elem, a.effect | i.effect | st)
          case _ => fail(s"`get` expects an array, found $ty")
      case EArrSet(array, index, value, stage) =>
        val a = infer(ctx, array)
        val ty = a.ty.get
        val st = stage.getOrElse(ty.stage)
        WF(ctx, st)
        assert(ctx.constraints.implyStEq(st, ty.stage), s"array stage ${ty.stage} does not match set stage $st")
        ty.base match
          case TArr(elem) =>
            val i = check(ctx, index, TInt.at(st))
            val v = check(ctx, value, elem)
            EArrSet(a, i, v, Some(st)).withType(TUnit.at(st), a.effect | i.effect | v.effect | st)
          case _ => fail(s"`set` expects an array, found $ty")
      case EArrLen(array, stage) =>
        val a = infer(ctx, array)
        val ty = a.ty.get
        val st = stage.getOrElse(ty.stage)
        WF(ctx, st)
        assert(ctx.constraints.implyStEq(st, ty.stage), s"array stage ${ty.stage} does not match len stage $st")
        ty.base match
          case TArr(_) => EArrLen(a, Some(st)).withType(TInt.at(st), a.effect | st)
          case _ => fail(s"`len` expects an array, found $ty")
      case EAscribe(operand, asTy) =>
        WF(ctx, asTy)
        val typed = check(ctx, operand, asTy)
        (mode, typed) match
          case (Mode.Elab, _: EPack) | (Mode.Core, _) => EAscribe(typed, asTy).withType(asTy, typed.effect)
          case (Mode.Elab, _) => typed
      case ETLam(typeVar, body) =>
        val fresh = Counter.fresh
        val renamed = Subst.expr(body, typeVar, TVar(fresh))
        val typed = infer(ctx + fresh, renamed)
        ETLam(fresh, typed).withType(TForallTy(fresh, typed.ty.get, typed.effect), Pure)
      case ETApp(e, arg) =>
        WF(ctx, arg)
        val typed = infer(ctx, e)
        ctx.constraints.assertStLeq(typed.ty.get.stage, Sta)
        typed.ty.get.base match
          case TForallTy(typeVar, body, effect) =>
            val result = Subst.ty(body, typeVar, arg)
            WF(ctx, result)
            ETApp(typed, arg).withType(result, typed.effect | effect)
          case other => fail(s"expected a type-polymorphic type, found $other")
      case ETypeDecl(name, params, ctors, body) =>
        val inner = ctx + (name, params, ctors)
        val (scope, fieldTypes) = params.foldLeft((inner, ctors.flatMap(_.fieldTypes))) {
          case ((scope, fieldTypes), param) if param.head.isUpper =>
            val name = if scope.tyEnv.contains(param) then Counter.fresh else param
            val renamed = if name == param then fieldTypes else fieldTypes.map(Subst.ty(_, param, TVar(name)))
            (scope + name, renamed)
          case ((scope, fieldTypes), param) =>
            val name = if scope.containsStVar(param) then Counter.fresh else param
            val renamed = if name == param then fieldTypes else fieldTypes.map(Subst.ty(_, param, SVar(name)))
            (scope + (name, Nil), renamed)
        }
        fieldTypes.foreach(WF(scope, _))
        val typed = infer(inner, body)
        WF(ctx, typed.ty.get)
        ETypeDecl(name, params, ctors, typed).withType(typed.ty.get, typed.effect)
      case ECon(name, typeArgs, args) =>
        val (owner, params, fieldTypes) = ctx.tyDefs.iterator.flatMap { d =>
          d.ctors.find(_.name == name).map(c => (d.name, d.params, c.fieldTypes))
        }.nextOption().getOrElse(fail(s"unknown constructor `$name`"))
        val resultTy = TCon(owner, typeArgs)
        WF(ctx, resultTy)
        assert(args.size == fieldTypes.size, s"constructor `$name` expects ${fieldTypes.size} arguments")
        val expectedArgTypes = params.zip(typeArgs).foldLeft(fieldTypes) {
          case (types, (param, st: Stage)) => types.map(Subst.ty(_, param, st))
          case (types, (param, ty: Type)) => types.map(Subst.ty(_, param, ty))
        }
        val checkedArgs = args.zip(expectedArgTypes).map { (arg, expected) =>
          WF(ctx, expected)
          check(ctx, arg, expected)
        }
        val argsEffect = checkedArgs.foldLeft(Pure)((effect, arg) => effect | arg.effect)
        ECon(name, typeArgs, checkedArgs).withType(resultTy, argsEffect)
      case EMatch(scrutinee, cases) =>
        val typed = infer(ctx, scrutinee)
        assert(ctx.constraints.implyStEq(typed.ty.get.stage, Sta), "matching requires a stage-1 data value")
        val (owner, args) = typed.ty.get.base match
          case TCon(name, types) => (name, types)
          case other => fail(s"matching requires a data type, found $other")
        assert(cases.nonEmpty, "matching requires at least one case")
        assert(cases.map(_.con).distinct.size == cases.size, "duplicate match cases")
        val scoped = cases.map { branch =>
          val (data, params, fieldTypes) = ctx.tyDefs.iterator.flatMap { d =>
            d.ctors.find(_.name == branch.con).map(c => (d.name, d.params, c.fieldTypes))
          }.nextOption().getOrElse(fail(s"unknown constructor `${branch.con}`"))
          assert(data == owner, s"constructor `${branch.con}` does not belong to `$owner`")
          assert(branch.binders.size == fieldTypes.size, s"wrong number of binders for `${branch.con}`")
          assert(branch.binders.distinct.size == branch.binders.size, s"duplicate binders in `${branch.con}`")
          val types = fieldTypes.map { fieldType =>
            params.zip(args).foldLeft(fieldType) {
              case (t, (param, arg: Stage)) => Subst.ty(t, param, arg)
              case (t, (param, arg: Type)) => Subst.ty(t, param, arg)
            }
          }
          types.foreach(WF(ctx, _))
          val scope = branch.binders.zip(types).foldLeft(ctx)(_ + _)
          (branch, scope)
        }
        val (first, scope) = scoped.head
        val body = infer(scope, first.body)
        val branches = first.copy(body = body) :: scoped.tail.map { (branch, scope) =>
          branch.copy(body = check(scope, branch.body, body.ty.get))
        }
        EMatch(typed, branches).withType(body.ty.get,
          branches.foldLeft(typed.effect)((effect, branch) => effect | branch.body.effect))

  def check(ctx: Ctx, expr: Expr, expected: Type): Expr = expr match
    case EPack(witness, payload) =>
      expected.base match
        case TExistsTy(hidden, bodyTy) =>
          WF(ctx, witness)
          val payloadTy = Subst.ty(bodyTy, hidden, witness)
          WF(ctx, payloadTy)
          val checked = check(ctx, payload, payloadTy)
          EPack(witness, checked).withType(expected, checked.effect)
        case _ => fail(s"pack requires an existential type, found $expected")
    case _ =>
      val typed = infer(ctx, expr)
      mode match
        case Mode.Elab => coerce(ctx, typed, expected)
        case Mode.Core =>
          assert(ctx.constraints.implyTyEq(typed.ty.get, expected),
            s"type mismatch: found ${typed.ty.get}, expected $expected")
          typed

  def coerce(ctx: Ctx, expr: Expr, expected: Type): Expr =
    val from = expr.ty.get
    if ctx.constraints.implyTyEq(from, expected) then expr.withType(expected)
    else (from.base, expected.base) match
      case (TInt, TInt) | (TFloat, TFloat) | (TBool, TBool) | (TUnit, TUnit) =>
        ctx.constraints.assertStLeq(from.stage, expected.stage)
        ELift(expr, expected.stage).withType(expected,
          expr.effect | (expected.stage ? (Pure, from.stage ? (CodeGen, Pure))))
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
        ctx.constraints.assertStLeq(expected.stage ? (bodyEffect, Pure), toEffect)
        val latent = bodyEffect | toEffect
        val lam = ELam(x, Some(toArg), body.withType(toRet, latent), Some(toRet)).withType(TFun(toArg, toRet, latent))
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
        converted.withType(converted.ty.get, expectedEffect)
        val lam = ESLam(fresh, converted, cs).withType(TForallSt(fresh, converted.ty.get, cs, expectedEffect))
        ELet(f, expr, lam).withType(expected, expr.effect | Pure)
      case _ => fail(s"cannot coerce type $from to $expected")

object Subst:
  def constraints(cs: List[StageConstraint], from: String, to: Stage): List[StageConstraint] =
    def subst(st: Stage): Stage = Stage.substitute(st, from, to)
    cs.map(c => StageConstraint(subst(c.lower), subst(c.upper)))

  def expr(e: Expr, from: String, to: Stage | Type): Expr =
    def stage(st: Stage): Stage = to match
      case target: Stage => Stage.substitute(st, from, target)
      case _: Type => st
    def expr(t: Expr): Expr = Subst.expr(t, from, to)
    def ty(t: Type): Type = to match
      case target: Stage => Subst.ty(t, from, target)
      case target: Type => Subst.ty(t, from, target)
    def cs(constraints: List[StageConstraint]): List[StageConstraint] =
      constraints.map(c => StageConstraint(stage(c.lower), stage(c.upper)))
    val compoundType = to.isInstanceOf[Type] && !to.isInstanceOf[TVar]
    val result = e match
      case EUnit => return EUnit
      case e: ENum => e.copy()
      case e: EFloat => e.copy()
      case e: EBool => e.copy()
      case e: EVar => e.copy()
      case e: ELoc => e.copy()
      case ESLam(s, _, _) if to.isInstanceOf[Stage] && s == from => return e
      case ESLam(s, body, constraints) if compoundType =>
        val fresh = Counter.fresh
        ESLam(fresh, expr(Subst.expr(body, s, SVar(fresh))), Subst.constraints(constraints, s, SVar(fresh)))
      case ESLam(s, body, constraints) => ESLam(s, expr(body), cs(constraints))
      case ESApp(t, s) => ESApp(expr(t), stage(s))
      case ETLam(typeVar, _) if to.isInstanceOf[Type] && typeVar == from => return e
      case ETLam(typeVar, body) if compoundType || to == TVar(typeVar) =>
        val fresh = Counter.fresh
        ETLam(fresh, expr(Subst.expr(body, typeVar, TVar(fresh))))
      case ETLam(typeVar, body) => ETLam(typeVar, expr(body))
      case ETApp(t, arg) => ETApp(expr(t), ty(arg))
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
      case EArrAlloc(n, init, st) => EArrAlloc(expr(n), expr(init), st.map(stage))
      case EArrGet(a, i, st) => EArrGet(expr(a), expr(i), st.map(stage))
      case EArrSet(a, i, v, st) => EArrSet(expr(a), expr(i), expr(v), st.map(stage))
      case EArrLen(a, st) => EArrLen(expr(a), st.map(stage))
      case EAscribe(t, tpe) => EAscribe(expr(t), ty(tpe))
      case ETypeDecl(name, params, ctors, body) =>
        val constructors = if params.contains(from) then ctors
          else ctors.map(c => Constructor(c.name, c.fieldTypes.map(ty)))
        ETypeDecl(name, params, constructors, expr(body))
      case ECon(name, typeArgs, args) =>
        ECon(name, typeArgs.map {
          case s: Stage => stage(s)
          case t: Type => ty(t)
        }, args.map(expr))
      case EMatch(scrutinee, cases) =>
        EMatch(expr(scrutinee), cases.map(c => c.copy(body = expr(c.body))))
      case EPack(witness, payload) => EPack(ty(witness), expr(payload))
      case EUnpack(typeVar, x, packed, body) if to.isInstanceOf[Type] && typeVar == from =>
        EUnpack(typeVar, x, expr(packed), body)
      case EUnpack(typeVar, x, packed, body) if compoundType || to == TVar(typeVar) =>
        val fresh = Counter.fresh
        EUnpack(fresh, x, expr(packed), expr(Subst.expr(body, typeVar, TVar(fresh))))
      case EUnpack(typeVar, x, packed, body) => EUnpack(typeVar, x, expr(packed), expr(body))
      case EIsApp(t) => EIsApp(expr(t))
      case ECBNApp(a, b) => ECBNApp(expr(a), expr(b))
    e.ty.foreach(t => result.withType(ty(t), stage(e.effect)))
    result

  def ty(tpe: Type, stageVar: String, to: Stage): Type =
    tpe match
      case TUnit | TInt | TBool | TFloat | TVar(_) => tpe
      case TAt(t, st) => TAt(ty(t, stageVar, to), Stage.substitute(st, stageVar, to))
      case TFun(arg, ret, eff) => TFun(ty(arg, stageVar, to), ty(ret, stageVar, to), Stage.substitute(eff, stageVar, to))
      case TRef(t) => TRef(ty(t, stageVar, to))
      case TArr(t) => TArr(ty(t, stageVar, to))
      case TForallTy(typeVar, t, eff) => TForallTy(typeVar, ty(t, stageVar, to), Stage.substitute(eff, stageVar, to))
      case TExistsTy(typeVar, t) => TExistsTy(typeVar, ty(t, stageVar, to))
      case TCon(name, args) => TCon(name, args.map {
        case st: Stage => Stage.substitute(st, stageVar, to)
        case t: Type => ty(t, stageVar, to)
      })
      case TForallSt(s, _, _, _) if s == stageVar => tpe
      case TForallSt(s, t, cs, eff) if Stage.variables(to)(s) =>
        val fresh = Counter.fresh
        val renamed = TForallSt(fresh, ty(t, s, SVar(fresh)), constraints(cs, s, SVar(fresh)), Stage.substitute(eff, s, SVar(fresh)))
        ty(renamed, stageVar, to)
      case TForallSt(s, t, cs, eff) => TForallSt(s, ty(t, stageVar, to), constraints(cs, stageVar, to), Stage.substitute(eff, stageVar, to))

  def ty(tpe: Type, from: String, to: Type): Type = tpe match
    case TVar(typeVar) if typeVar == from => to
    case TUnit | TInt | TBool | TFloat | TVar(_) => tpe
    case TAt(t, st) => ty(t, from, to).at(st)
    case TFun(arg, ret, effect) => TFun(ty(arg, from, to), ty(ret, from, to), effect)
    case TRef(t) => TRef(ty(t, from, to))
    case TArr(t) => TArr(ty(t, from, to))
    case TForallTy(typeVar, _, _) if typeVar == from => tpe
    case TForallTy(typeVar, t, effect) =>
      val fresh = Counter.fresh
      TForallTy(fresh, ty(ty(t, typeVar, TVar(fresh)), from, to), effect)
    case TExistsTy(typeVar, _) if typeVar == from => tpe
    case TExistsTy(typeVar, t) =>
      val fresh = Counter.fresh
      TExistsTy(fresh, ty(ty(t, typeVar, TVar(fresh)), from, to))
    case TForallSt(s, t, cs, effect) =>
      val fresh = Counter.fresh
      TForallSt(fresh, ty(ty(t, s, SVar(fresh)), from, to),
        constraints(cs, s, SVar(fresh)), Stage.substitute(effect, s, SVar(fresh)))
    case TCon(name, args) => TCon(name, args.map {
      case t: Type => ty(t, from, to)
      case st: Stage => st
    })

def freshenStageBinder(lam: ESLam): ESLam =
  val fresh = Counter.fresh
  ESLam(fresh, Subst.expr(lam.body, lam.s, SVar(fresh)),
    Subst.constraints(lam.constraints, lam.s, SVar(fresh)))

def fail(message: String): Nothing =
  throw TypeException(message)

def assert(cond: Boolean, message: => String): Unit =
  if (!cond) then throw TypeException(message)
