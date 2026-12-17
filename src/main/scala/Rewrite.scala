package instar.egg

import ENode.*

def rewrite(eg: EGraph, id: EClassId, node: ENode): EGraph =
  def isNum(childId: EClassId, n: Int): Boolean =
    eg.classes(find(eg, childId)).contains(Num(n))

  node match
    case BinOp("+", a, b) =>
      val eg1 = equate(eg, id, BinOp("+", b, a))
      if isNum(a, 0) then union(eg1, id, b)
      else if isNum(b, 0) then union(eg1, id, a)
      else eg1
    case BinOp("*", a, b) =>
      if isNum(a, 0) || isNum(b, 1) then union(eg, id, a)
      else if isNum(b, 0) || isNum(a, 1) then union(eg, id, b)
      else eg
    case _ => eg
