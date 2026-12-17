package instar.interp

import instar.syntax.*
import instar.Counter.clear
import instar.egg.{EClassId, ENode, Egg}

enum Value:
  case VUnit
  case VNum(i: Int)
  case VBool(b: Boolean)
  case VLoc(loc: Loc)
  case VSClo(st: String, body: Expr, ρ: Env, ς: StEnv)
  case VClo(x: String, argTy: Option[Type], body: Expr, retTy: Option[Type], ρ: Env, ς: StEnv)
  case VBNClo(x: String, argTy: Option[Type], body: Expr, retTy: Option[Type], ρ: Env, ς: StEnv)
  case VNode(id: EClassId)
  case VCode(t: Expr)
  case VThunk(e: Expr, ρ: Env, ς: StEnv)

extension (t: Option[Type])
  // Assuming well-formedness of types
  def erase: Option[Type] =
    t match
      case Some(TCode(t1)) => Some(t1)
      case _ => t

import Stage.*
import Expr.*
import Type.*
import Value.*

type Env = Map[String, Loc]
type Store = Map[Loc, Value]
type StEnv = Map[String, Stage]

type Cont = (Value, Store, Egg, MCont) => (Value, Store)
type MCont = (Value, Store) => (Value, Store)

def evalPrim(op: String, v1: Value, v2: Value): Value =
  (op, v1, v2) match
    case ("+", VNum(i1), VNum(i2)) => VNum(i1 + i2)
    case ("-", VNum(i1), VNum(i2)) => VNum(i1 - i2)
    case ("*", VNum(i1), VNum(i2)) => VNum(i1 * i2)
    case ("/", VNum(i1), VNum(i2)) => VNum(i1 / i2)
    case ("<=", VNum(i1), VNum(i2)) => VBool(i1 <= i2)
    case (">=", VNum(i1), VNum(i2)) => VBool(i1 >= i2)
    case ("<", VNum(i1), VNum(i2)) => VBool(i1 < i2)
    case (">", VNum(i1), VNum(i2)) => VBool(i1 > i2)
    case ("==", VNum(i1), VNum(i2)) => VBool(i1 == i2)
    case ("!=", VNum(i1), VNum(i2)) => VBool(i1 != i2)

def evalPrimUnary(op: String, v: Value): Value =
  (op, v) match
    case ("-", VNum(i)) => VNum(-i)

def evalStVar(s: Stage, ς: StEnv): Stage =
  s match
    case SVar(st) => ς(st)
    case _ => s

def evalExprStage(s: Option[Stage], ς: StEnv): Stage =
  s match
    case Some(st) => evalStVar(st, ς)
    case None => Sta

def materialize(ids: List[EClassId], resultId: EClassId, σ: Store, egg: Egg,
                k: Cont, γ: MCont): (Value, Store) =
  ids match
    case Nil => k(VCode(egg.lookup(resultId).get), σ, egg, γ)
    case id :: remaining =>
      reflectEggCode(id, σ, egg, { case (VNode(`id`), σ1, egg1, γ1) =>
        materialize(remaining, resultId, σ1, egg1, k, γ1)
      }, γ)

def reflectEggCode(id: EClassId, σ: Store, egg: Egg, k: Cont, γ: MCont): (Value, Store) =
  val rhs = egg.toExpr(id)
  val (x, egg1) = egg.bindClass(id)
  k(VNode(id), σ, egg1, { case (VCode(body), σ1) =>
    γ(VCode(ELet(x, rhs, body)), σ1)
  })

def reflect(rhs: Expr, σ: Store, egg: Egg, k: Cont, γ: MCont): (Value, Store) =
  val (x, id, egg1) = egg.bindResult()
  k(VNode(id), σ, egg1, { case (VCode(body), σ1) =>
    γ(VCode(ELet(x, rhs, body)), σ1)
  })

def reflectEgg(node: ENode, σ: Store, egg: Egg, k: Cont, γ: MCont): (Value, Store) =
  val (id, egg1) = egg.addNode(node)
  k(VNode(id), σ, egg1, γ)

def commit(k: Cont): Cont = {
  case (VNode(id), σ, egg, γ) =>
    val saturated = egg.saturated
    val bindingOrder = saturated.idsToBind(id) // compute the evaluation order of ids
    materialize(bindingOrder, id, σ, saturated, k, γ)
  case (v, σ, egg, γ) => k(v, σ, egg, γ)
}

def reify(e: Expr, ρ: Env, ς: StEnv, σ: Store, egg: Egg, γ: MCont): (Value, Store) =
  eval(e, ρ, ς, σ, egg, commit((v, σ1, _, γ1) => γ1(v, σ1)), γ)

def lift(k: Cont)(v: Value, σ: Store, egg: Egg, γ: MCont): (Value, Store) = v match
  case VUnit => reflectEgg(ENode.Unit, σ, egg, k, γ)
  case VNum(i) => reflectEgg(ENode.Num(i), σ, egg, k, γ)
  case VBool(b) => reflectEgg(ENode.Bool(b), σ, egg, k, γ)
  case VLoc(l) => reflect(ELoc(l), σ, egg, k, γ)
  case VClo(x, argTy, body, retTy, ρf, ςf) =>
    val l = σ.size
    val (y, paramId, bodyEgg) = egg.addVariable()
    val σ1 = σ + (l -> VNode(paramId))
    reify(body, ρf + (x -> l), ςf, σ1, bodyEgg, { case (VCode(t), σ2) =>
      reflectEgg(ENode.Lam(y, argTy.erase, t, retTy.erase), σ2, egg, k, γ)
    })

def eval(e: Expr, ρ: Env, ς: StEnv, σ: Store, egg: Egg, k: Cont, γ: MCont): (Value, Store) =
  e match
    case EUnit =>
      k(VUnit, σ, egg, γ)
    case ENum(i) =>
      k(VNum(i), σ, egg, γ)
    case EBool(b) =>
      k(VBool(b), σ, egg, γ)
    case ELoc(l) =>
      k(VLoc(l), σ, egg, γ)
    case EVar(x) =>
      σ(ρ(x)) match
        case VThunk(arg, ρf, ςf) => eval(arg, ρf, ςf, σ, egg, k, γ)
        case v => k(v, σ, egg, γ)
    case ESLam(x, body) =>
      k(VSClo(x, body, ρ, ς), σ, egg, γ)
    case ESApp(e, st) =>
      eval(e, ρ, ς, σ, egg, { case (VSClo(x, body, ρf, ςf), σ1, egg1, γ1) =>
        eval(body, ρf, ςf + (x -> evalStVar(st, ς)), σ1, egg1, k, γ1)
      }, γ)
    case ELam(x, argTy, e, retTy) =>
      k(VClo(x, argTy, e, retTy, ρ, ς), σ, egg, γ)
    case EBNLam(x, argTy, e, retTy) =>
      k(VBNClo(x, argTy, e, retTy, ρ, ς), σ, egg, γ)
    case EApp(e1, e2, s) if evalExprStage(s, ς) == Sta =>
      eval(e1, ρ, ς, σ, egg, {
        case (VBNClo(x, _, body, _, ρf, ςf), σ1, egg1, γ1) =>
          val v2 = VThunk(e2, ρ, ς)
          val l = σ1.size
          eval(body, ρf + (x -> l), ςf, σ1 + (l -> v2), egg1, k, γ1)
        case (VClo(x, _, body, _, ρf, ςf), σ1, egg1, γ1) =>
          eval(e2, ρ, ς, σ1, egg1, { case (v2, σ2, egg2, γ2) =>
            val l = σ2.size
            eval(body, ρf + (x -> l), ςf, σ2 + (l -> v2), egg2, k, γ2)
          }, γ1)
      }, γ)
    case EApp(e1, e2, s) if evalExprStage(s, ς) == Dyn =>
      eval(e1, ρ, ς, σ, egg, commit { case (VCode(fn), σ1, egg1, γ1) =>
        eval(e2, ρ, ς, σ1, egg1, commit { case (VCode(arg), σ2, egg2, γ2) =>
          reflect(EApp1(fn, arg), σ2, egg2, k, γ2)
        }, γ1)
      }, γ)
    case ELift(e, to) if evalStVar(to, ς) == Sta =>
      eval(e, ρ, ς, σ, egg, k, γ)
    case ELift(e, to) if evalStVar(to, ς) == Dyn =>
      eval(e, ρ, ς, σ, egg, lift(k), γ)
    case ERun(e) =>
      reify(e, ρ, ς, σ, egg, { case (VCode(t), σ1) =>
        eval(t, Map(), Map(), σ1, egg, k, γ)
      })
    case ELet(x, rhs, body) =>
      eval(rhs, ρ, ς, σ, egg, { (v, σ1, egg1, γ1) =>
        val l = σ1.size
        eval(body, ρ + (x -> l), ς, σ1 + (l -> v), egg1, k, γ1)
      }, γ)
    case ELetRec(f, rhs, e) =>
      eval(rhs, ρ, ς, σ, egg, {
        case (closure: VClo, σ1, egg1, γ1) =>
          val l = σ1.size
          val v = closure.copy(ρ = closure.ρ + (f -> l))
          eval(e, ρ + (f -> l), ς, σ1 + (l -> v), egg1, k, γ1)
        case (closure: VSClo, σ1, egg1, γ1) =>
          val l = σ1.size
          val v = closure.copy(ρ = closure.ρ + (f -> l))
          eval(e, ρ + (f -> l), ς, σ1 + (l -> v), egg1, k, γ1)
      }, γ)
    case ECond(e1, e2, e3, s) if evalExprStage(s, ς) == Sta =>
      eval(e1, ρ, ς, σ, egg, { case (VBool(b), σ1, egg1, γ1) =>
        if b then eval(e2, ρ, ς, σ1, egg1, k, γ1)
        else eval(e3, ρ, ς, σ1, egg1, k, γ1)
      }, γ)
    case ECond(e1, e2, e3, s) if evalExprStage(s, ς) == Dyn =>
      eval(e1, ρ, ς, σ, egg, commit { case (VCode(condition), σ1, egg1, γ1) =>
        reify(e2, ρ, ς, σ1, egg1, { case (VCode(thenCode), σ2) =>
          reify(e3, ρ, ς, σ2, egg1, { case (VCode(elseCode), σ3) =>
            reflect(ECond1(condition, thenCode, elseCode), σ3, egg1, k, γ1)
          })
        })
      }, γ)
    case EBinOp(op, e1, e2, s) if evalExprStage(s, ς) == Sta =>
      eval(e1, ρ, ς, σ, egg, { case (v1, σ1, egg1, γ1) =>
        eval(e2, ρ, ς, σ1, egg1, { case (v2, σ2, egg2, γ2) =>
          k(evalPrim(op, v1, v2), σ2, egg2, γ2)
        }, γ1)
      }, γ)
    case EBinOp("/", e1, e2, s) if evalExprStage(s, ς) == Dyn =>
      eval(e1, ρ, ς, σ, egg, commit { case (VCode(left), σ1, egg1, γ1) =>
        eval(e2, ρ, ς, σ1, egg1, commit { case (VCode(right), σ2, egg2, γ2) =>
          reflect(EBinOp1("/", left, right), σ2, egg2, k, γ2)
        }, γ1)
      }, γ)
    case EBinOp(op, e1, e2, s) if evalExprStage(s, ς) == Dyn =>
      eval(e1, ρ, ς, σ, egg, { case (VNode(id1), σ1, egg1, γ1) =>
        eval(e2, ρ, ς, σ1, egg1, { case (VNode(id2), σ2, egg2, γ2) =>
          reflectEgg(ENode.BinOp(op, id1, id2), σ2, egg2, k, γ2)
        }, γ1)
      }, γ)
    case EUnaryOp(op, e, s) if evalExprStage(s, ς) == Sta =>
      eval(e, ρ, ς, σ, egg, { case (v, σ1, egg1, γ1) =>
        k(evalPrimUnary(op, v), σ1, egg1, γ1)
      }, γ)
    case EUnaryOp(op, e, s) if evalExprStage(s, ς) == Dyn =>
      eval(e, ρ, ς, σ, egg, { case (VNode(id), σ1, egg1, γ1) =>
        reflectEgg(ENode.UnaryOp(op, id), σ1, egg1, k, γ1)
      }, γ)
    case EAlloc(e, s) if evalExprStage(s, ς) == Sta =>
      eval(e, ρ, ς, σ, egg, { case (v, σ1, egg1, γ1) =>
        val l = σ1.size
        k(VLoc(l), σ1 + (l -> v), egg1, γ1)
      }, γ)
    case EAlloc(e, s) if evalExprStage(s, ς) == Dyn =>
      eval(e, ρ, ς, σ, egg, commit { case (VCode(value), σ1, egg1, γ1) =>
        reflect(EAlloc1(value), σ1, egg1, k, γ1)
      }, γ)
    case EDeref(e, s) if evalExprStage(s, ς) == Sta =>
      eval(e, ρ, ς, σ, egg, { case (VLoc(l), σ1, egg1, γ1) =>
        k(σ1(l), σ1, egg1, γ1)
      }, γ)
    case EDeref(e, s) if evalExprStage(s, ς) == Dyn =>
      eval(e, ρ, ς, σ, egg, commit { case (VCode(ref), σ1, egg1, γ1) =>
        reflect(EDeref1(ref), σ1, egg1, k, γ1)
      }, γ)
    case EAssign(e1, e2, s) if evalExprStage(s, ς) == Sta =>
      eval(e1, ρ, ς, σ, egg, { case (VLoc(l), σ1, egg1, γ1) =>
        eval(e2, ρ, ς, σ1, egg1, { case (v2, σ2, egg2, γ2) =>
          k(VUnit, σ2 + (l -> v2), egg2, γ2)
        }, γ1)
      }, γ)
    case EAssign(e1, e2, s) if evalExprStage(s, ς) == Dyn =>
      eval(e1, ρ, ς, σ, egg, commit { case (VCode(ref), σ1, egg1, γ1) =>
        eval(e2, ρ, ς, σ1, egg1, commit { case (VCode(value), σ2, egg2, γ2) =>
          reflect(EAssign1(ref, value), σ2, egg2, k, γ2)
        }, γ1)
      }, γ)
    case EAscribe(e, _) => eval(e, ρ, ς, σ, egg, k, γ)
    case EFix(f, e, s) if evalExprStage(s, ς) == Sta =>
      eval(e, ρ, ς, σ, egg, {
        case (closure: VClo, σ1, egg1, γ1) =>
          val l = σ1.size
          val v = closure.copy(ρ = closure.ρ + (f -> l))
          k(v, σ1 + (l -> v), egg1, γ1)
        case (closure: VSClo, σ1, egg1, γ1) =>
          val l = σ1.size
          val v = closure.copy(ρ = closure.ρ + (f -> l))
          k(v, σ1 + (l -> v), egg1, γ1)
      }, γ)
    case EFix(f, e, s) if evalExprStage(s, ς) == Dyn =>
      val l = σ.size
      val ρ1 = ρ + (f -> l)
      val (g, selfId, bodyEgg) = egg.addVariable("f")
      val σ1 = σ + (l -> VNode(selfId))
      reify(e, ρ1, ς, σ1, bodyEgg, { case (VCode(body), σ2) =>
        reflect(EFix(g, body, Some(Sta)), σ2, egg, k, γ)
      })
    case ECBNApp(e1, e2) =>
      eval(e1, ρ, ς, σ, egg, { case (VClo(x, _, body, _, ρf, ςf), σ1, egg1, γ1) =>
        val v2 = VThunk(e2, ρ, ς)
        val l = σ1.size
        eval(body, ρf + (x -> l), ςf, σ1 + (l -> v2), egg1, k, γ1)
      }, γ)

def eval(e: Expr): (Value, Store) =
  clear
  eval(e, Map(), Map(), Map(), Egg(), commit((v, σ, _, γ) => γ(v, σ)), (v, σ) => (v, σ))
