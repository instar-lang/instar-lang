package instar.syntax

import scala.language.implicitConversions

enum Stage:
  case SNum(n: Int)
  case SVar(s: String)
  case SJoin(left: Stage, right: Stage)
  case SCase(cond: Stage, static: Stage, dynamic: Stage)

  def |(other: Stage): Stage = Stage.join(this, other)

  def ?(static: Stage, dynamic: Stage): Stage = Stage.scase(this, static, dynamic)

object Stage:
  def join(left: Stage, right: Stage): Stage = (left, right) match
    case (SNum(a), SNum(b)) => SNum(a.max(b))
    case _ => SJoin(left, right)

  def scase(cond: Stage, static: Stage, dynamic: Stage): Stage = cond match
    case SNum(1) => static
    case SNum(2) => dynamic
    case _ => SCase(cond, static, dynamic)

  def variables(stage: Stage): Set[String] = stage match
    case SNum(_) => Set.empty
    case SVar(name) => Set(name)
    case SJoin(a, b) => variables(a) ++ variables(b)
    case SCase(c, a, b) => variables(c) ++ variables(a) ++ variables(b)

  def substitute(stage: Stage, from: String, to: Stage): Stage = stage match
    case SVar(name) if name == from => to
    case SJoin(a, b) => join(substitute(a, from, to), substitute(b, from, to))
    case SCase(c, a, b) => scase(substitute(c, from, to), substitute(a, from, to), substitute(b, from, to))
    case other => other

case class StageConstraint(lower: Stage, upper: Stage)

enum Type:
  case TUnit, TInt, TBool, TFloat
  case TFun(t1: Type, t2: Type, effect: Stage = Pure)
  case TRef(t: Type)
  case TArr(t: Type)
  case TForallSt(s: String, t: Type, constraints: List[StageConstraint] = Nil, effect: Stage = Pure)
  case TAt(t: Type, s: Stage)
  // Experimental:
  // Forall && Existential
  case TVar(x: String)
  case TForallTy(x: String, t: Type)
  case TExistsTy(x: String, t: Type)
  // ADT type constructor
  case TCon(name: String, args: List[Stage | Type])

  def stage: Stage = this match
    case TAt(_, s) => s
    case _ => Sta

  def base: Type = this match
    case TAt(t, _) => t.base
    case t => t

  def at(target: Stage = stage): Type =
    val t = base
    if target == t.stage then t else TAt(t, target)

  def erase: Type = base match
    case TFun(arg, ret, _) => TFun(arg.erase, ret.erase)
    case TRef(inner) => TRef(inner.erase)
    case TArr(inner) => TArr(inner.erase)
    case TForallTy(x, body) => TForallTy(x, body.erase)
    case TExistsTy(x, body) => TExistsTy(x, body.erase)
    case TCon(name, args) => TCon(name, args.map {
      case t: Type => t.erase
      case _: Stage => Sta
    })
    case t => t

type Loc = Int

enum Expr:
  var ty: Option[Type] = None
  var effect: Stage = Pure
  def withType(t: Type, eff: Stage = effect): Expr = { ty = Some(t); effect = eff; this }
  case EUnit
  case ENum(i: Int)
  case EFloat(d: Double)
  case EBool(b: Boolean)
  case EVar(name: String)
  case ESLam(s: String, body: Expr, constraints: List[StageConstraint] = Nil)
  case ESApp(e: Expr, st: Stage)
  case ELam(x: String, argTy: Option[Type], body: Expr, retTy: Option[Type])
  case EBNLam(x: String, argTy: Option[Type], body: Expr, retTy: Option[Type])
  case EApp(e1: Expr, e2: Expr, st: Option[Stage])
  case ELift(t: Expr, to: Stage)
  case ERun(t: Expr)
  case ELet(x: String, rhs: Expr, body: Expr)
  case ELetRec(f: String, rhs: Expr, body: Expr, st: Option[Stage] = None)
  case ECond(e1: Expr, e2: Expr, e3: Expr, st: Option[Stage])
  case EBinOp(op: String, e1: Expr, e2: Expr, st: Option[Stage])
  case EUnaryOp(op: String, e: Expr, st: Option[Stage])
  case EAlloc(e: Expr, st: Option[Stage])
  case EDeref(e: Expr, st: Option[Stage])
  case EAssign(e1: Expr, e2: Expr, st: Option[Stage])
  // Arrays
  case EArrAlloc(n: Expr, init: Expr, st: Option[Stage])
  case EArrGet(a: Expr, i: Expr, st: Option[Stage])
  case EArrSet(a: Expr, i: Expr, v: Expr, st: Option[Stage])
  case EArrLen(a: Expr, st: Option[Stage])
  case EAscribe(e: Expr, asTy: Type)
  case EEffCast(e: Expr, to: Stage)
  // Experimental:
  case ELoc(l: Loc)
  // Extend the language to allow programmers to inspect code values
  case EIsApp(e: Expr)
  case ECBNApp(e1: Expr, e2: Expr)
  // Forall types
  case ETLam(x: String, body: Expr)
  case ETApp(e: Expr, argTy: Type)
  // Existential types
  case EPack(witness: Type, e: Expr)
  case EUnpack(tyName: String, x: String, packed: Expr, body: Expr)
  // ADTs, first stage only
  case ETypeDecl(name: String, params: List[String], ctors: List[Constructor], body: Expr)
  case ECon(name: String, args: List[Expr])
  case EMatch(scrutinee: Expr, cases: List[MatchCase])

case class Constructor(name: String, fields: List[Type])
case class MatchCase(con: String, binders: List[String], body: Expr)

val Sta = Stage.SNum(1)
val Dyn = Stage.SNum(2)
val Pure = Sta
val CodeGen = Dyn

extension (e: Expr)
  def isPure: Boolean =
    e match
      case EUnit | ENum(_) | EFloat(_) | EBool(_) | EVar(_) => true
      case ESLam(_, _, _) | ELam(_, _, _, _) | EBNLam(_, _, _, _) => true
      case ETLam(_, _) => true
      case EBinOp(_, _, _, _) | EUnaryOp(_, _, _) => true
      case ESApp(_, _) | EApp(_, _, _) => false
      case ETApp(e, _) => e.isPure
      case EPack(_, e) => e.isPure
      case EUnpack(_, _, packed, body) => packed.isPure && body.isPure
      case ELift(t, _) => false
      case EAlloc(_, _) | EDeref(_, _) | EAssign(_, _, _) => false
      case EArrAlloc(_, _, _) | EArrGet(_, _, _) | EArrSet(_, _, _, _) | EArrLen(_, _) => false
      case ERun(t) => t.isPure
      case ELet(_, rhs, body) => rhs.isPure && body.isPure
      case ELetRec(_, rhs, body, _) => rhs.isPure && body.isPure
      case ECond(e1, e2, e3, _) => e1.isPure && e2.isPure && e3.isPure
      case EAscribe(e, _) => e.isPure
      case ECon(_, args) => args.forall(_.isPure)
      case EMatch(scrutinee, cases) => scrutinee.isPure && cases.forall(_.body.isPure)
      case ETypeDecl(_, _, _, body) => body.isPure
      case EEffCast(e, _) => e.isPure
      case _ => false

  def freeVar: Set[String] =
    e match
      case EUnit | ENum(_) | EFloat(_) | EBool(_) | ELoc(_) => Set()
      case EVar(x) => Set(x)
      case ESLam(s, body, _) => body.freeVar
      case ESApp(e, _) => e.freeVar
      case ETLam(_, body) => body.freeVar
      case ETApp(e, _) => e.freeVar
      case EPack(_, e) => e.freeVar
      case EUnpack(_, x, packed, body) => packed.freeVar ++ (body.freeVar - x)
      case ELam(x, _, body, _) => body.freeVar - x
      case EBNLam(x, _, body, _) => body.freeVar - x
      case EApp(e1, e2, _) => e1.freeVar ++ e2.freeVar
      case ECBNApp(e1, e2) => e1.freeVar ++ e2.freeVar
      case ELift(t, _) => t.freeVar
      case ERun(t) => t.freeVar
      case ELet(x, rhs, body) => rhs.freeVar ++ (body.freeVar - x)
      case ELetRec(f, rhs, body, _) => (rhs.freeVar - f) ++ (body.freeVar - f)
      case ECond(e1, e2, e3, _) => e1.freeVar ++ e2.freeVar ++ e3.freeVar
      case EBinOp(_, e1, e2, _) => e1.freeVar ++ e2.freeVar
      case EUnaryOp(_, e, _) => e.freeVar
      case EAlloc(e, _) => e.freeVar
      case EDeref(e, _) => e.freeVar
      case EAssign(e1, e2, _) => e1.freeVar ++ e2.freeVar
      case EArrAlloc(n, init, _) => n.freeVar ++ init.freeVar
      case EArrGet(a, i, _) => a.freeVar ++ i.freeVar
      case EArrSet(a, i, v, _) => a.freeVar ++ i.freeVar ++ v.freeVar
      case EArrLen(a, _) => a.freeVar
      case EAscribe(e, _) => e.freeVar
      case EEffCast(e, _) => e.freeVar
      case EIsApp(e) => e.freeVar
      case ECon(_, args) => args.foldLeft(Set[String]())((acc, a) => acc ++ a.freeVar)
      case EMatch(scrutinee, cases) =>
        cases.foldLeft(scrutinee.freeVar)((acc, c) => acc ++ (c.body.freeVar -- c.binders))
      case ETypeDecl(_, _, _, body) => body.freeVar

  // We only use this function to substitute the binding variable with the argument (which is always a pure, atomic expression),
  // and all variables after reflect are distinct, so we do not need to consider variable capture here.
  def subst(from: String, to: Expr): Expr =
    e match
      case EUnit | ENum(_) | EFloat(_) | EBool(_) => e
      case EVar(x) => if x == from then to else e
      case ESLam(s, body, constraints) => ESLam(s, body.subst(from, to), constraints)
      case ESApp(e, st) => ESApp(e.subst(from, to), st)
      case ETLam(x, body) => ETLam(x, body.subst(from, to))
      case ETApp(e, argTy) => ETApp(e.subst(from, to), argTy)
      case EPack(witness, e) => EPack(witness, e.subst(from, to))
      case EUnpack(tyName, x, packed, body) =>
        EUnpack(tyName, x, packed.subst(from, to),
          if x == from then body else body.subst(from, to))
      case EIsApp(e) => EIsApp(e.subst(from, to))
      case ECBNApp(e1, e2) => ECBNApp(e1.subst(from, to), e2.subst(from, to))
      case ELoc(_) => e
      case ELam(x, argTy, body, retTy) =>
        ELam(x, argTy, body.subst(from, to), retTy)
      case EApp(e1, e2, st) => EApp(e1.subst(from, to), e2.subst(from, to), st)
      case ELift(t, s) => ELift(t.subst(from, to), s)
      case ERun(t) => ERun(t.subst(from, to))
      case ELet(x, rhs, body) =>
        ELet(x, rhs.subst(from, to), body.subst(from, to))
      case ELetRec(f, rhs, body, st) =>
        ELetRec(f, rhs.subst(from, to), body.subst(from, to), st)
      case ECond(e1, e2, e3, s) =>
        ECond(e1.subst(from, to), e2.subst(from, to), e3.subst(from, to), s)
      case EBinOp(op, e1, e2, s) => EBinOp(op, e1.subst(from, to), e2.subst(from, to), s)
      case EUnaryOp(op, e, s) => EUnaryOp(op, e.subst(from, to), s)
      case EAlloc(e, s) => EAlloc(e.subst(from, to), s)
      case EDeref(e, s) => EDeref(e.subst(from, to), s)
      case EAssign(e1, e2, s) => EAssign(e1.subst(from, to), e2.subst(from, to), s)
      case EArrAlloc(n, init, s) => EArrAlloc(n.subst(from, to), init.subst(from, to), s)
      case EArrGet(a, i, s) => EArrGet(a.subst(from, to), i.subst(from, to), s)
      case EArrSet(a, i, v, s) => EArrSet(a.subst(from, to), i.subst(from, to), v.subst(from, to), s)
      case EArrLen(a, s) => EArrLen(a.subst(from, to), s)
      case EAscribe(e, asTy) => EAscribe(e.subst(from, to), asTy)
      case ECon(name, args) =>
        ECon(name, args.map(_.subst(from, to)))
      case EMatch(scrutinee, cases) =>
        EMatch(
          scrutinee.subst(from, to),
          cases.map { c =>
            if c.binders.contains(from) then c
            else MatchCase(c.con, c.binders, c.body.subst(from, to))
          },
        )
      case ETypeDecl(name, params, ctors, body) =>
        ETypeDecl(name, params, ctors, body.subst(from, to))
      case EEffCast(e, eff) => EEffCast(e.subst(from, to), eff)

given Conversion[Stage, Option[Stage]] = Some(_)

import Type.*
import Expr.*

def ENum1(i: Int): Expr = ENum(i)
def ENum2(i: Int): Expr = ELift2(ENum(i))
def EBool1(b: Boolean): Expr = EBool(b)
def EBool2(b: Boolean): Expr = ELift2(EBool(b))
def EApp1(e1: Expr, e2: Expr): Expr = EApp(e1, e2, Some(Sta))
def EApp2(e1: Expr, e2: Expr): Expr = EApp(e1, e2, Some(Dyn))
def ECond1(e1: Expr, e2: Expr, e3: Expr): Expr = ECond(e1, e2, e3, Some(Sta))
def ECond2(e1: Expr, e2: Expr, e3: Expr): Expr = ECond(e1, e2, e3, Some(Dyn))
def EBinOp1(op: String, e1: Expr, e2: Expr): Expr = EBinOp(op, e1, e2, Some(Sta))
def EBinOp2(op: String, e1: Expr, e2: Expr): Expr = EBinOp(op, e1, e2, Some(Dyn))
def EUnaryOp1(op: String, e: Expr): Expr = EUnaryOp(op, e, Some(Sta))
def EUnaryOp2(op: String, e: Expr): Expr = EUnaryOp(op, e, Some(Dyn))
def EAlloc1(e: Expr): Expr = EAlloc(e, Some(Sta))
def EAlloc2(e: Expr): Expr = EAlloc(e, Some(Dyn))
def EDeref1(e: Expr): Expr = EDeref(e, Some(Sta))
def EDeref2(e: Expr): Expr = EDeref(e, Some(Dyn))
def EAssign1(e1: Expr, e2: Expr): Expr = EAssign(e1, e2, Some(Sta))
def EAssign2(e1: Expr, e2: Expr): Expr = EAssign(e1, e2, Some(Dyn))
def EArrAlloc1(n: Expr, init: Expr): Expr = EArrAlloc(n, init, Some(Sta))
def EArrAlloc2(n: Expr, init: Expr): Expr = EArrAlloc(n, init, Some(Dyn))
def EArrGet1(a: Expr, i: Expr): Expr = EArrGet(a, i, Some(Sta))
def EArrGet2(a: Expr, i: Expr): Expr = EArrGet(a, i, Some(Dyn))
def EArrSet1(a: Expr, i: Expr, v: Expr): Expr = EArrSet(a, i, v, Some(Sta))
def EArrSet2(a: Expr, i: Expr, v: Expr): Expr = EArrSet(a, i, v, Some(Dyn))
def EArrLen1(a: Expr): Expr = EArrLen(a, Some(Sta))
def EArrLen2(a: Expr): Expr = EArrLen(a, Some(Dyn))

// Note: they lift term to stage 1/2, but lift itself can only be at stage 1
def ELift1(e: Expr): Expr = ELift(e, Sta)
def ELift2(e: Expr): Expr = ELift(e, Dyn)
