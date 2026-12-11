package instar.typing

import instar.syntax.*
import Stage.*
import Type.*
import Subst.subst

object StageConstraints:
  type Assignment = Map[String, Int]

  extension (left: Stage)
    infix def <=(right: Stage): StageConstraint =
      StageConstraint(left, right)

    infix def ===(right: Stage): List[StageConstraint] =
      List(left <= right, right <= left)

  extension (left: Type)
    infix def ===(right: Type): (Type, Type) = (left, right)

  extension (constraints: List[StageConstraint])
    infix def ===(other: List[StageConstraint]): (List[StageConstraint], List[StageConstraint]) =
      (constraints, other)

    infix def |=(claim: StageConstraint): Boolean =
      val variables = (claim :: constraints)
        .flatMap(c => Stage.variables(c.lower) ++ Stage.variables(c.upper)).distinct.sorted
      val satisfyingAssignments = allAssignments(variables).filter { assignment =>
        constraints.forall(c => satisfies(assignment, c))
      }
      satisfyingAssignments.forall(assignment => satisfies(assignment, claim))

    infix def |=(claims: List[StageConstraint]): Boolean =
      claims.forall(claim => constraints |= claim)

    infix def |=(claim: Product2[List[StageConstraint], List[StageConstraint]]): Boolean =
      constraints.|=(claim._1, claim._2)

    def |=(left: List[StageConstraint], right: List[StageConstraint]): Boolean =
      ((constraints ++ left) |= right) && ((constraints ++ right) |= left)

    infix def |=(claim: (Type, Type)): Boolean =
      val (left, right) = claim
      if !(constraints |= (left.stage === right.stage)) then false
      else (left.base, right.base) match
        case (TUnit, TUnit) | (TInt, TInt) | (TFloat, TFloat) | (TBool, TBool) => true
        case (TFun(la, lb, le), TFun(ra, rb, re)) =>
          (constraints |= (la === ra)) && (constraints |= (lb === rb)) && (constraints |= (le === re))
        case (TRef(a), TRef(b)) => constraints |= (a === b)
        case (TArr(a), TArr(b)) => constraints |= (a === b)
        case (TVar(a), TVar(b)) => a == b
        case (TCon(a, xs), TCon(b, ys)) =>
          a == b && xs.size == ys.size && xs.zip(ys).forall {
            case (x: Stage, y: Stage) => constraints |= (x === y)
            case (x: Type, y: Type) => constraints |= (x === y)
            case _ => false
          }
        case (TForallTy(leftTypeVar, a, ae), TForallTy(rightTypeVar, b, be)) =>
          val fresh = TVar(Counter.fresh)
          (constraints |= (a.subst(leftTypeVar -> fresh) === b.subst(rightTypeVar -> fresh))) && (constraints |= (ae === be))
        case (TExistsTy(leftTypeVar, a), TExistsTy(rightTypeVar, b)) =>
          val fresh = TVar(Counter.fresh)
          constraints |= (a.subst(leftTypeVar -> fresh) === b.subst(rightTypeVar -> fresh))
        case (TForallSt(s1, a, ac, ae), TForallSt(s2, b, bc, be)) =>
          val fresh = Counter.fresh
          val ac1 = ac.subst(s1 -> SVar(fresh))
          val bc1 = bc.subst(s2 -> SVar(fresh))
          val inner = constraints ++ ac1
          val leftEffect = Stage.substitute(ae, s1, SVar(fresh))
          val rightEffect = Stage.substitute(be, s2, SVar(fresh))
          (constraints |= (ac1 === bc1)) &&
            (inner |= (a.subst(s1 -> SVar(fresh)) === b.subst(s2 -> SVar(fresh)))) &&
            (inner |= (leftEffect === rightEffect))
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
