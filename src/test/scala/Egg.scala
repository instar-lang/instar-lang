package instar.egg

import instar.syntax.*
import instar.syntax.Expr.*
import ENode.*

class EggTest extends munit.FunSuite:
  test("a body variable leaves the enclosing result bindings unchanged") {
    val (x, resultId, egg) = Egg().bindResult()
    val (y, paramId, bodyEgg) = egg.addVariable()

    assertEquals(egg.cache, Map[EClassId, Expr](resultId -> EVar(x)))
    assertEquals(bodyEgg.cache, egg.cache)
    assertEquals(bodyEgg.lookup(paramId), Some(EVar(y)))
    assert(!egg.eg.memo.contains(Var(y)))
  }

  test("saturation preserves a binding when its e-class merges with another ID") {
    val (x, egg1) = Egg().addNode(Var("x"))
    val (neg, egg2) = egg1.addNode(UnaryOp("-", x))
    val (name, egg3) = egg2.bindClass(neg)
    val (zero, egg4) = egg3.addNode(Num(0))
    val (sum, egg5) = egg4.addNode(BinOp("+", neg, zero))

    val egg = egg5.saturated
    assertEquals(egg.lookup(sum), Some(EVar(name)))
    assertEquals(egg.idsToBind(sum), Nil)
  }

class EGraphTest extends munit.FunSuite:
  test("adding a known node reuses the class without allocating a new ID") {
    val (a, g1) = add(empty, Var("a"))
    val (fa, g2) = add(g1, UnaryOp("-", a))
    val (again, g3) = add(g2, UnaryOp("-", a))
    assertEquals((a, fa), (0, 1))
    assertEquals(again, fa)
    assertEquals(g3, g2)
    assertEquals(g2.classes.size, 2)
  }

  test("selection follows only dependencies of the result") {
    val (x, g1) = add(empty, Var("x"))
    val (one, g2) = add(g1, Num(1))
    val (sum, g3) = add(g2, BinOp("+", x, one))
    val (_, g4) = add(g3, BinOp("-", x, one))
    val (square, eg) = add(g4, BinOp("*", sum, sum))

    assertEquals(select(eg, square).keys.toList, List(x, one, sum, square))
  }

  test("insertion and rewriting both reject division") {
    val (x, eg) = add(empty, Num(1))
    val division = BinOp("/", x, x)
    intercept[IllegalArgumentException](add(eg, division))
    intercept[IllegalArgumentException](equate(eg, x, division))
  }

  test("union restores congruence through parents and grandparents") {
    val (a, g1) = add(empty, Var("a"))
    val (b, g2) = add(g1, Var("b"))
    val (fa, g3) = add(g2, UnaryOp("-", a))
    val (fb, g4) = add(g3, UnaryOp("-", b))
    val (left, g5) = add(g4, BinOp("*", fa, fb))
    val (right, g6) = add(g5, BinOp("*", fb, fa))

    val g = union(g6, a, b)
    assertEquals(g6.classes.size, 6)
    assertEquals(g.classes.size, 3)
    assertEquals(find(g, a), find(g, b))
    assertEquals(find(g, fa), find(g, fb))
    assertEquals(find(g, left), find(g, right))
    val f = find(g, fa)
    assertEquals(g.classes(find(g, left)).toList, List(BinOp("*", f, f)))
    assertEquals(g.memo.size, 4)
    assertEquals(add(g, BinOp("*", fb, fa)), (find(g, left), g))
    assertEquals(rebuild(g), g)
    assertEquals(union(g, b, a), g)
    val (next, _) = add(g, Num(7))
    assertEquals(next, 6)
  }

  test("saturation applies rules to alternatives introduced in earlier rounds") {
    val (a, g1) = add(empty, Var("a"))
    val (fa, g2) = add(g1, UnaryOp("f", a))

    def rewrite(g: EGraph, id: EClassId, n: ENode): EGraph = n match
      case UnaryOp("f", x) => equate(g, id, UnaryOp("g", x))
      case UnaryOp("g", x) => union(g, id, x)
      case _ => g

    val g = saturate(g2, rewrite)
    assertEquals(find(g, a), find(g, fa))
    assertEquals(g.classes.size, 1)
    assertEquals(g.memo.size, 3)
    assertEquals(saturate(g, rewrite), g)
  }

  test("extraction compares the costs of children and avoids cycles") {
    val (a, g1) = add(empty, Var("a"))
    val (b, g2) = add(g1, Var("b"))
    val (fa, g3) = add(g2, UnaryOp("-", a))
    val (big, g4) = add(g3, BinOp("*", fa, fa))
    val (small, g5) = add(g4, UnaryOp("-", b))

    val merged = union(g5, big, small)
    val result = select(merged, big)
    assertEquals(result.keys.toList, List(b, find(merged, big)))
    assertEquals(result(find(merged, big)), UnaryOp("-", b))
    val cyclic = union(merged, fa, a)
    assertEquals(select(cyclic, fa)(find(cyclic, fa)), Var("a"))
    assertEquals(select(cyclic, big)(find(cyclic, big)), UnaryOp("-", b))
  }

  test("x + 0 and 0 + x simplify to x without changing the original graph") {
    val (x, g1) = add(empty, Var("x"))
    val (zero, g2) = add(g1, Num(0))
    val (left, g3) = add(g2, BinOp("+", zero, x))
    val (right, eg) = add(g3, BinOp("+", x, zero))
    val g = saturate(eg)

    assertNotEquals(find(eg, right), find(eg, x))
    assertEquals(find(g, left), find(g, x))
    assertEquals(find(g, right), find(g, x))
    assertEquals(extract(g, right), EVar("x"))
    assertEquals(saturate(g), g)
  }

  test("x * 1 and 1 * x simplify to x") {
    val (x, g1) = add(empty, Var("x"))
    val (one, g2) = add(g1, Num(1))
    val (left, g3) = add(g2, BinOp("*", one, x))
    val (right, g4) = add(g3, BinOp("*", x, one))
    val g = saturate(g4)

    assertEquals(extract(g, left), EVar("x"))
    assertEquals(extract(g, right), EVar("x"))
  }

  test("x * 0 and 0 * x simplify to zero") {
    val (x, g1) = add(empty, Var("x"))
    val (zero, g2) = add(g1, Num(0))
    val (left, g3) = add(g2, BinOp("*", zero, x))
    val (right, g4) = add(g3, BinOp("*", x, zero))
    val g = saturate(g4)

    assertEquals(extract(g, left), ENum(0))
    assertEquals(extract(g, right), ENum(0))
  }

  test("a saturated graph can be extended using an old class ID") {
    val (zero, g1) = add(empty, Num(0))
    val (one, g2) = add(g1, Num(1))
    val (sum, g3) = add(g2, BinOp("+", zero, one))
    val (n, g4) = add(saturate(g3), Num(42))
    val (product, g5) = add(g4, BinOp("*", one, n))
    val ELet(_, rhs, _) = extract(g5, product)
    assertEquals(rhs, EBinOp1("*", ENum(1), ENum(42)))
    assertEquals(find(g5, sum), find(g5, one))

    val eg = saturate(g5)
    assertEquals(extract(eg, product), ENum(42))
    assertEquals(saturate(eg), eg)
  }

  test("identical sums share one e-class before saturation") {
    val (a, g1) = add(empty, Var("a"))
    val (one, g2) = add(g1, Num(1))
    val (left, g3) = add(g2, BinOp("+", a, one))
    val (right, g4) = add(g3, BinOp("+", a, one))
    assertEquals(left, right)
    assertEquals(g3, g4)

    val (square, eg) = add(g4, BinOp("*", left, right))
    assertEquals(eg.classes.size, 4)
    val ELet(x, rhs, ELet(y, product, result)) = extract(eg, square)
    assertEquals(rhs, EBinOp1("+", EVar("a"), ENum(1)))
    assertEquals(product, EBinOp1("*", EVar(x), EVar(x)))
    assertEquals(result, EVar(y))
  }

  test("free variables stay distinct from generated binding names") {
    instar.Counter.clear
    val (a, g1) = add(empty, Var("x0"))
    val (one, g2) = add(g1, Num(1))
    val (sum, g3) = add(g2, BinOp("+", a, one))
    val (x, g4) = add(g3, Var("x1"))
    val (id, eg) = add(g4, BinOp("*", sum, x))
    assertEquals(extract(eg, id).freeVar, Set("x0", "x1"))
  }

  test("commutativity merges two classes and canonicalizes a pre-existing product") {
    val (a, g1) = add(empty, Var("a"))
    val (one, g2) = add(g1, Num(1))
    val (left, g3) = add(g2, BinOp("+", a, one))
    val (right, g4) = add(g3, BinOp("+", one, a))
    val (product, g5) = add(g4, BinOp("*", left, right))
    assertNotEquals(left, right)

    val eg = saturate(g5)
    val sum = find(eg, left)
    assertEquals(find(eg, right), sum)
    assertEquals(eg.classes(sum).size, 2)
    assertEquals(eg.classes(find(eg, product)).head, BinOp("*", sum, sum))
    assertEquals(add(eg, BinOp("*", right, left)), (find(eg, product), eg))
    assertEquals(saturate(eg), eg)
  }
