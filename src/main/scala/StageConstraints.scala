package instar.typing

import instar.syntax.*
import Stage.*
import Type.*

object StageConstraints:
  type Assignment = Map[String, Int]

  extension (constraints: List[StageConstraint])
    def implyStLeq(lower: Stage, upper: Stage): Boolean =
      val variables = (constraints.flatMap(c => Stage.variables(c.lower) ++ Stage.variables(c.upper)) ++
        Stage.variables(lower) ++ Stage.variables(upper)).distinct.sorted
      val satisfyingAssignments = allAssignments(variables).filter { assignment =>
        constraints.forall(constraint => satisfies(assignment, constraint))
      }
      satisfyingAssignments.forall { assignment =>
        satisfies(assignment, StageConstraint(lower, upper))
      }

    def implyStEq(a: Stage, b: Stage): Boolean =
      constraints.implyStLeq(a, b) && constraints.implyStLeq(b, a)

    def assertStLeq(lower: Stage, upper: Stage): Unit =
      assert(constraints.implyStLeq(lower, upper),
        s"stage constraint $lower <= $upper is not entailed")

    def implyCsEq(a: List[StageConstraint], b: List[StageConstraint]): Boolean =
      a.forall(c => (constraints ++ b).implyStLeq(c.lower, c.upper)) &&
        b.forall(c => (constraints ++ a).implyStLeq(c.lower, c.upper))

    def implyTyEq(left: Type, right: Type): Boolean =
      if !constraints.implyStEq(left.stage, right.stage) then false
      else (left.base, right.base) match
        case (TUnit, TUnit) | (TInt, TInt) | (TFloat, TFloat) | (TBool, TBool) => true
        case (TFun(la, lb, le), TFun(ra, rb, re)) =>
          constraints.implyTyEq(la, ra) && constraints.implyTyEq(lb, rb) && constraints.implyStEq(le, re)
        case (TRef(a), TRef(b)) => constraints.implyTyEq(a, b)
        case (TArr(a), TArr(b)) => constraints.implyTyEq(a, b)
        case (TVar(a), TVar(b)) => a == b
        case (TCon(a, xs), TCon(b, ys)) =>
          a == b && xs.size == ys.size && xs.zip(ys).forall {
            case (x: Stage, y: Stage) => constraints.implyStEq(x, y)
            case (x: Type, y: Type) => constraints.implyTyEq(x, y)
            case _ => false
          }
        case (TForallTy(leftTypeVar, a, ae), TForallTy(rightTypeVar, b, be)) =>
          val fresh = TVar(Counter.fresh)
          constraints.implyTyEq(Subst.ty(a, leftTypeVar, fresh), Subst.ty(b, rightTypeVar, fresh)) && constraints.implyStEq(ae, be)
        case (TExistsTy(leftTypeVar, a), TExistsTy(rightTypeVar, b)) =>
          val fresh = TVar(Counter.fresh)
          constraints.implyTyEq(Subst.ty(a, leftTypeVar, fresh), Subst.ty(b, rightTypeVar, fresh))
        case (TForallSt(s1, a, ac, ae), TForallSt(s2, b, bc, be)) =>
          val fresh = Counter.fresh
          val ac1 = Subst.constraints(ac, s1, SVar(fresh))
          val bc1 = Subst.constraints(bc, s2, SVar(fresh))
          constraints.implyCsEq(ac1, bc1) &&
            (constraints ++ ac1).implyTyEq(Subst.ty(a, s1, SVar(fresh)), Subst.ty(b, s2, SVar(fresh))) &&
            (constraints ++ ac1).implyStEq(Stage.substitute(ae, s1, SVar(fresh)), Stage.substitute(be, s2, SVar(fresh)))
        case _ => false

  def allAssignments(variables: List[String]): Iterator[Assignment] = variables match
    case Nil => Iterator(Map.empty[String, Int])
    case name :: rest =>
      allAssignments(rest).flatMap { assignment =>
        Iterator(1, 2).map(stage => assignment + (name -> stage))
      }

  def satisfies(assignment: Assignment, constraint: StageConstraint): Boolean =
    evaluate(constraint.lower, assignment) <= evaluate(constraint.upper, assignment)

  def evaluate(stage: Stage, assignment: Assignment): Int = stage match
    case Stage.SNum(1) => 1
    case Stage.SNum(2) => 2
    case Stage.SVar(name) => assignment(name)
    case SJoin(a, b) => evaluate(a, assignment).max(evaluate(b, assignment))
    case SCase(c, a, b) => evaluate(if evaluate(c, assignment) == 1 then a else b, assignment)
    case other => throw TypeException(s"unsupported stage $other; expected 1 or 2")
