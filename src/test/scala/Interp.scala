package instar.interp

import instar.syntax.*
import instar.syntax.given
import Stage.*
import Expr.*
import Type.*
import Value.*

trait Base extends munit.FunSuite {
  def testEval(e: Expr, str: String): Unit =
    val (v, _) = eval(e)
    assertEquals(v.toString, str)
}

class EGraphStagingTest extends munit.FunSuite {
  import instar.egg.*
  import instar.egg.ENode.*

  val identityMCont: MCont = (v, σ) => (v, σ)

  test("reflectEgg passes the new e-class ID and graph to its continuation") {
    instar.Counter.clear
    val (a, g1) = add(empty, Var("a"))
    val (one, g2) = add(g1, Num(1))
    val sum = BinOp("+", a, one)
    val store: Store = Map(0 -> VNum(7))
    val result = reflectEgg(sum, store, Egg(g2), {
      case (VNode(id), σ, egg, γ) =>
        assertEquals(id, 2)
        assertEquals(egg.eg.classes(id).toList, List(sum))
        assertEquals(add(egg.eg, sum), (id, egg.eg))
        assert(egg.cache.isEmpty)
        assert(γ eq identityMCont)
        γ(VNode(id), σ)
    }, identityMCont)
    assertEquals(result, (VNode(2), store))
    assertEquals(instar.Counter.x, 0)
  }

  test("eval inserts one let for an allocation and registers its result variable") {
    val e = EAlloc2(ENum2(1))
    val k: Cont = {
      case (VNode(id), σ, egg, γ) =>
        val EVar(x) = egg.lookup(id).get
        assertEquals(egg.eg.memo.keySet, Set[ENode](Num(1), Var(x)))
        assertEquals(egg.eg.memo(Var(x)), id)
        γ(VCode(EDeref1(EVar(x))), σ.updated(0, VNum(7)))
    }
    val (VCode(t), σ1) = eval(e, Map(), Map(), Map(), Egg(), k, identityMCont)
    val ELet(x, init, body) = t
    assertEquals(init, EAlloc1(ENum(1)))
    assertEquals(body, EDeref1(EVar(x)))
    assertEquals(σ1(0), VNum(7))
  }

  test("reflectEggCode binds an existing e-class without adding a variable node") {
    val (x, g1) = add(empty, Var("x"))
    val (one, g2) = add(g1, Num(1))
    val (sum, g3) = add(g2, BinOp("+", x, one))
    val (alias, g4) = add(g3, BinOp("+", one, x))
    val eg = union(g4, sum, alias)

    val k: Cont = {
      case (VNode(id), σ, egg, γ) =>
        assertEquals(id, alias)
        assertEquals(egg.eg, eg)
        assertEquals(egg.cache.keySet, Set(find(eg, sum)))
        γ(VCode(egg.lookup(id).get), σ)
    }
    val (VCode(t), _) = reflectEggCode(alias, Map(), Egg(eg), k, identityMCont)
    val ELet(name, rhs, result) = t
    assertEquals(rhs, EBinOp1("+", EVar("x"), ENum(1)))
    assertEquals(result, EVar(name))
  }

  test("lookup returns atoms and leaves unbound computations unresolved") {
    val (x, g1) = add(empty, Var("x"))
    val (neg, eg) = add(g1, UnaryOp("-", x))
    val egg = Egg(eg)

    assertEquals(egg.lookup(x), Some(EVar("x")))
    assertEquals(egg.lookup(neg), None)
    assertEquals(egg.toExpr(neg), EUnaryOp1("-", EVar("x")))
  }

  test("toExpr resolves a merged ID and reuses its bound child") {
    val (x, g1) = add(empty, Var("x"))
    val (one, g2) = add(g1, Num(1))
    val (sum, g3) = add(g2, BinOp("+", x, one))
    val (square, g4) = add(g3, BinOp("*", sum, sum))
    val (zero, g5) = add(g4, Num(0))
    val (alias, g6) = add(g5, BinOp("+", square, zero))
    val eg = union(g6, alias, square)

    val k = commit { case (VCode(result), σ, egg, γ) =>
      val boundSum = egg.cache(sum)
      assertEquals(egg.toExpr(square), EBinOp1("*", boundSum, boundSum))
      assertEquals(result, egg.cache(find(egg.eg, square)))
      assertEquals(egg.lookup(square), Some(result))
      assertEquals(egg.lookup(alias), Some(result))
      γ(VCode(result), σ)
    }
    k(VNode(square), Map(), Egg(eg), identityMCont)
  }

  test("materialize reflects a shared dependency once before its uses") {
    val (x, g1) = add(empty, Var("x"))
    val (one, g2) = add(g1, Num(1))
    val (sum, g3) = add(g2, BinOp("+", x, one))
    val (square, eg) = add(g3, BinOp("*", sum, sum))

    val k = commit { case (VCode(result), σ, egg, γ) =>
      assertEquals(egg.eg, saturate(eg))
      assertEquals(egg.cache.keySet, Set(sum, square))
      assertEquals(egg.idsToBind(square), Nil)
      assertEquals(result, egg.cache(square))
      γ(VCode(result), σ)
    }
    val (VCode(t), _) = k(VNode(square), Map(), Egg(eg), identityMCont)
    val ELet(a, rhs1, ELet(b, rhs2, result)) = t
    assertEquals(rhs1, EBinOp1("+", EVar("x"), ENum(1)))
    assertEquals(rhs2, EBinOp1("*", EVar(a), EVar(a)))
    assertEquals(result, EVar(b))
  }

  test("commit retains the saturated graph and binds only the requested e-class and its dependencies") {
    val (x, g1) = add(empty, Var("x"))
    val (one, g2) = add(g1, Num(1))
    val (sum, g3) = add(g2, BinOp("+", x, one))
    val (unused, eg) = add(g3, BinOp("-", x, one))
    val store: Store = Map(0 -> VNum(7))
    val k = commit { case (VCode(result), σ, egg, γ) =>
      assertEquals(result, egg.cache(sum))
      assertEquals(σ, store)
      assertEquals(egg.eg, saturate(eg))
      assertEquals(egg.cache.keySet, Set(sum))
      assertEquals(add(egg.eg, BinOp("+", one, x)), (sum, egg.eg))
      assert(egg.eg.classes.contains(unused))
      assertEquals(egg.lookup(sum), Some(result))
      γ(VCode(EUnaryOp1("-", result)), σ)
    }
    val (VCode(ELet(a, rhs, body)), σ) = k(VNode(sum), store, Egg(eg), identityMCont)
    assertEquals(rhs, EBinOp1("+", EVar("x"), ENum(1)))
    assertEquals(body, EUnaryOp1("-", EVar(a)))
    assertEquals(σ, store)
  }

  test("commit resolves an expression simplified to a constant without inserting a let") {
    val (x, g1) = add(empty, Var("x"))
    val (zero, g2) = add(g1, Num(0))
    val (product, eg) = add(g2, BinOp("*", x, zero))
    val k = commit { case (VCode(result), σ, egg, γ) =>
      assertEquals(result, ENum(0))
      assert(egg.cache.isEmpty)
      assert(γ eq identityMCont)
      assertEquals(egg.lookup(product), Some(result))
      γ(VCode(result), σ)
    }
    val (v, _) = k(VNode(product), Map(), Egg(eg), identityMCont)
    assertEquals(v, VCode(ENum(0)))
  }

  test("reify forwards a static result without materializing unused arithmetic") {
    instar.Counter.clear
    val sum = EBinOp2("+", ENum2(2), ENum2(3))
    val e = ELet("_", sum, ENum(7))
    val finish: MCont = (v, σ) => (v, σ.updated(0, v))

    val (v, σ) = reify(e, Map(), Map(), Map(), Egg(), finish)
    assertEquals(v, VNum(7))
    assertEquals(σ(0), VNum(7))
    assertEquals(instar.Counter.x, 0)
  }

  test("a nested lambda leaves the outer meta-continuation for reification") {
    val finish: MCont = (v, σ) =>
      val VNum(calls) = σ(0)
      assertEquals(calls, 0)
      (v, σ.updated(0, VNum(calls + 1)))

    val e = ELift2(ELam("x", None, EAlloc2(EVar("x")), None))
    val (VCode(t), σ1) = reify(e, Map(), Map(), Map(0 -> VNum(0)), Egg(), finish)
    assertEquals(σ1(0), VNum(1))
    assertEquals(eval(EDeref1(EApp1(t, ENum(7))))._1, VNum(7))
  }

  test("allocation commits its operand and leaves unrelated arithmetic unbound") {
    val sum = EBinOp2("+", ENum2(2), ENum2(3))
    val unused = EBinOp2("-", ENum2(2), ENum2(3))
    val e = ELet("_", unused, EAlloc2(sum))
    val (VCode(t), _) = eval(e, Map(), Map(), Map(), Egg(), {
      case (VNode(id), σ, egg, γ) =>
        val EVar(x) = egg.cache(id)
        assertEquals(egg.eg.classes(id).head, Var(x))
        val memo = egg.eg.memo
        val difference = memo(BinOp("-", memo(Num(2)), memo(Num(3))))
        assert(!egg.cache.contains(difference))
        γ(VCode(EVar(x)), σ)
    }, identityMCont)
    val ELet(a, rhs, ELet(r, alloc, result)) = t
    assertEquals(rhs, EBinOp1("+", ENum(2), ENum(3)))
    assertEquals(alloc, EAlloc1(EVar(a)))
    assertEquals(result, EVar(r))
  }

  test("application commits the function before evaluating the argument") {
    val fn = ELift2(ELam("x", None, EVar("x"), None))
    val arg = ELet("_", EAlloc2(ENum2(0)), EBinOp2("+", ENum2(2), ENum2(3)))
    val (VCode(t), _) = eval(EApp2(fn, arg))
    val ELet(f, _: ELam, ELet(_, alloc, ELet(a, sum, ELet(y, call, result)))) = t
    assertEquals(alloc, EAlloc1(ENum(0)))
    assertEquals(sum, EBinOp1("+", ENum(2), ENum(3)))
    assertEquals(call, EApp1(EVar(f), EVar(a)))
    assertEquals(result, EVar(y))
    assertEquals(eval(t)._1, VNum(5))
  }

  test("assignment commits the reference before evaluating the right-hand side") {
    val ref = ELift2(EAlloc1(ENum(0)))
    val value = ELet("_", EAlloc2(ENum2(1)), ENum2(7))
    val e = EAssign2(ref, value)
    val (VCode(t), _) = eval(e)
    val ELet(x, loc, ELet(_, alloc, ELet(y, write, result))) = t
    assertEquals(loc, ELoc(0))
    assertEquals(alloc, EAlloc1(ENum(1)))
    assertEquals(write, EAssign1(EVar(x), ENum(7)))
    assertEquals(result, EVar(y))
    val (VUnit, σ) = eval(ERun(e))
    assertEquals(σ(0), VNum(7))
  }

  test("division commits the left operand before evaluating the right operand") {
    val left = EBinOp2("+", ENum2(2), ENum2(4))
    val right = ELet("_", EAlloc2(ENum2(0)), ENum2(3))
    val (VCode(t), _) = eval(EBinOp2("/", left, right))
    val ELet(x, sum, ELet(_, alloc, ELet(y, division, result))) = t
    assertEquals(sum, EBinOp1("+", ENum(2), ENum(4)))
    assertEquals(alloc, EAlloc1(ENum(0)))
    assertEquals(division, EBinOp1("/", EVar(x), ENum(3)))
    assertEquals(result, EVar(y))
    assertEquals(eval(t)._1, VNum(2))
  }

  test("division shares a single binding for equivalent operands") {
    val left = EBinOp2("+", ENum2(2), ENum2(3))
    val right = EBinOp2("+", ENum2(3), ENum2(2))
    val (VCode(t), _) = eval(EBinOp2("/", left, right))
    val ELet(x, sum, ELet(y, division, result)) = t
    assertEquals(sum, EBinOp1("+", ENum(2), ENum(3)))
    assertEquals(division, EBinOp1("/", EVar(x), EVar(x)))
    assertEquals(result, EVar(y))
    assertEquals(eval(t)._1, VNum(1))
  }

  test("an effect result cannot reuse an existing variable in the graph") {
    instar.Counter.clear
    val (id, eg) = add(empty, Var("x0"))
    val e = ELet("_", EAlloc2(ENum2(1)), EVar("x"))
    val (VCode(t), _) = reify(e, Map("x" -> 0), Map(), Map(0 -> VNode(id)), Egg(eg), identityMCont)
    val ELet(r, _: EAlloc, result) = t
    assertNotEquals(r, "x0")
    assertEquals(result, EVar("x0"))
    assertEquals(t.freeVar, Set("x0"))
  }

  test("generated lambda and fix binders leave outer variables free") {
    val lambda = ELift2(ELam("arg", None, EVar("outer"), None))
    for (name, e) <- List("x0" -> lambda, "f0" -> EFix("f", lambda, Dyn)) do
      instar.Counter.clear
      val (id, eg) = add(empty, Var(name))
      val (VCode(t), _) = reify(e, Map("outer" -> 0), Map(), Map(0 -> VNode(id)), Egg(eg), identityMCont)
      assertEquals(t.freeVar, Set(name))
  }

  test("a later merge with zero preserves earlier uses of the literal") {
    val difference = EBinOp2("-", ENum2(0), ENum2(2))
    val zero = EBinOp2("*", ENum2(0), ENum2(3))
    val (VCode(t), _) = eval(EBinOp2("-", difference, zero))
    assert(t.freeVar.isEmpty)
    assertEquals(eval(t)._1, VNum(-2))
  }

  test("reify simplifies the graph after reflection") {
    val one = EBinOp2("+", ENum2(0), ENum2(1))
    val e = EBinOp2("*", one, ENum2(42))
    eval(e, Map(), Map(), Map(), Egg(), {
      case (node @ VNode(id), σ, egg, γ) =>
        val eg = egg.eg
        val BinOp("*", sum, n) = eg.classes(id).head
        assert(eg.classes(sum).head.isInstanceOf[ENode.BinOp])
        assertEquals(eg.classes(n).head, Num(42))
        γ(node, σ)
    }, identityMCont)
    assertEquals(eval(e)._1, VCode(ENum(42)))
  }

  test("reify preserves nested operands and the store") {
    val (a, egg) = Egg().addNode(Var("a"))
    val σ: Store = Map(0 -> VNum(7), 1 -> VNode(a))
    val sum = EBinOp2("+", EVar("a"), ENum2(1))
    val product = EBinOp2("*", sum, ENum2(2))
    val (VCode(t), σ1) = reify(product, Map("a" -> 1), Map(), σ, egg, identityMCont)
    val ELet(x, add, ELet(y, multiply, result)) = t
    assertEquals(add, EBinOp1("+", EVar("a"), ENum(1)))
    assertEquals(multiply, EBinOp1("*", EVar(x), ENum(2)))
    assertEquals(result, EVar(y))
    assertEquals(σ1, σ)
  }

  test("reify shares commuted operands in a lambda") {
    val a = EBinOp2("+", EVar("x"), ENum2(1))
    val b = EBinOp2("+", ENum2(1), EVar("x"))
    val e = ELift2(ELam("x", None, EBinOp2("*", a, b), None))
    val (VCode(t), _) = eval(e)
    val ELet(_, ELam(_, _, body, _), _) = t
    val ELet(x, _: EBinOp, ELet(y, product, result)) = body
    assertEquals(product, EBinOp1("*", EVar(x), EVar(x)))
    assertEquals(result, EVar(y))
    assertEquals(eval(EApp1(t, ENum(3)))._1, VNum(16))
  }

  test("reify simplifies both the result and operands of a lambda body") {
    def bodyOf(e: Expr): Expr =
      val (VCode(ELet(_, ELam(_, _, body, _), _)), _) = eval(ELift2(ELam("x", None, e, None)))
      body

    assertEquals(bodyOf(EBinOp2("+", ENum2(0), EVar("x"))), EVar("x0"))
    val one = EBinOp2("+", ENum2(1), ENum2(0))
    assertEquals(bodyOf(EBinOp2("+", one, EVar("x"))),
      ELet("x1", EBinOp1("+", ENum(1), EVar("x0")), EVar("x1")))
  }

  test("reify emits only the arithmetic reachable from the result") {
    val sum = EBinOp2("+", ENum2(1), ENum2(2))
    assertEquals(eval(ELet("_", sum, ENum2(42)))._1, VCode(ENum(42)))
    assertEquals(eval(sum)._1, VCode(ELet("x0", EBinOp1("+", ENum(1), ENum(2)), EVar("x0"))))
  }

  test("a pure conditional contributes only its test and result variable to the outer e-graph") {
    val branch = ECond2(EBool2(true), ENum2(1), ENum2(2))
    val (VCode(t), _) = eval(branch, Map(), Map(), Map(), Egg(), {
      case (VNode(id), σ, egg, γ) =>
        val EVar(x) = egg.lookup(id).get
        assertEquals(egg.eg.memo.keySet, Set[ENode](Bool(true), Var(x)))
        γ(VCode(EVar(x)), σ)
    }, identityMCont)
    val ELet(x, rhs, result) = t
    assertEquals(rhs, ECond1(EBool(true), ENum(1), ENum(2)))
    assertEquals(result, EVar(x))
  }

  test("a conditional does not force the operands of a product simplified to zero") {
    val sum = EBinOp2("+", EVar("x"), ENum2(1))
    val product = EBinOp2("*", sum, ENum2(0))
    val branch = ECond2(EBool2(true), EVar("b"), ENum2(7))
    val body = ELet("b", product, branch)
    val (VCode(t), _) = eval(ELift2(ELam("x", None, body, None)))
    val ELet(_, ELam(_, _, code, _), _) = t
    val ELet(y, rhs, result) = code
    assertEquals(rhs, ECond1(EBool(true), ENum(0), ENum(7)))
    assertEquals(result, EVar(y))
  }

  test("an unused reflected conditional keeps its binding and its dependencies") {
    val sum = EBinOp2("+", ENum2(2), ENum2(3))
    val cond = ECond2(EBinOp2(">", sum, ENum2(0)), ENum2(1), ENum2(2))
    val (VCode(t), _) = eval(ELet("_", cond, ENum2(42)))
    val ELet(a, add, ELet(c, test, ELet(_, branch, result))) = t
    assertEquals(add, EBinOp1("+", ENum(2), ENum(3)))
    assertEquals(test, EBinOp1(">", EVar(a), ENum(0)))
    assertEquals(branch, ECond1(EVar(c), ENum(1), ENum(2)))
    assertEquals(result, ENum(42))
  }

  test("an unused fix is reflected while an unused lambda stays in the e-graph") {
    val lambda = ELift2(ELam("x", None, EVar("x"), None))
    assertEquals(eval(ELet("_", lambda, ENum2(42)))._1, VCode(ENum(42)))
    val (VCode(t), _) = eval(ELet("_", EFix("f", lambda, Dyn), ENum2(42)))
    val ELet(_, _: EFix, result) = t
    assertEquals(result, ENum(42))
    assertEquals(eval(t)._1, VNum(42))
  }

  test("an unused lambda leaves its captured expression available") {
    val sum = EBinOp2("+", ENum2(2), ENum2(3))
    val cond = ECond2(EBinOp2(">", EVar("a"), ENum2(0)), ENum2(1), ENum2(2))
    val f = ELift2(ELam("x", None, ELet("_", cond, EVar("x")), None))
    val (VCode(t), _) = eval(ELet("a", sum, ELet("_", f, EVar("a"))))
    assert(t.freeVar.isEmpty)
    assertEquals(eval(t)._1, VNum(5))
  }

  test("each branch and the continuation bind an uncommitted outer sum locally") {
    val x = EVar("x")
    val sum = EBinOp2("+", x, ENum2(1))
    val commuted = EBinOp2("+", ENum2(1), x)
    val branch = ECond2(EBinOp2(">", x, ENum2(0)), sum, commuted)
    val body = ELet("a", sum, EBinOp2("*", branch, sum))
    val (VCode(t), _) = eval(ELift2(ELam("x", None, body, None)))

    val ELet(_, ELam(param, _, code, _), _) = t
    val ELet(c, test, ELet(b, cond, ELet(a, add, ELet(p, product, result)))) = code
    assertEquals(test, EBinOp1(">", EVar(param), ENum(0)))
    assertEquals(add, EBinOp1("+", EVar(param), ENum(1)))
    val ECond(condition, ifTrue, ifFalse, _) = cond
    assertEquals(condition, EVar(c))
    for branchCode <- List(ifTrue, ifFalse) do
      val ELet(local, rhs, body) = branchCode
      assertEquals(rhs, add)
      assertEquals(body, EVar(local))
    assertEquals(product, EBinOp1("*", EVar(b), EVar(a)))
    assertEquals(result, EVar(p))
    assertEquals(eval(EApp1(t, ENum(3)))._1, VNum(16))
    assertEquals(eval(EApp1(t, ENum(-3)))._1, VNum(4))
  }

  test("both branches reuse a sum committed by the condition") {
    val sum = EBinOp2("+", ENum2(2), ENum2(3))
    val test = EBinOp2(">", EVar("a"), ENum2(0))
    val branch = ECond2(test, EVar("a"), EBinOp2("+", ENum2(3), ENum2(2)))
    val (VCode(t), _) = eval(ELet("a", sum, branch))
    val ELet(a, add, ELet(c, condition, ELet(b, cond, result))) = t
    assertEquals(add, EBinOp1("+", ENum(2), ENum(3)))
    assertEquals(condition, EBinOp1(">", EVar(a), ENum(0)))
    assertEquals(cond, ECond1(EVar(c), EVar(a), EVar(a)))
    assertEquals(result, EVar(b))
    assertEquals(eval(t)._1, VNum(5))
  }

  test("a commit inside one branch cannot bind a sibling or the continuation") {
    val sum = EBinOp2("+", EVar("x"), ENum2(1))
    val inner = ELet("a", sum, ECond2(EBool2(true), EVar("a"), ENum2(0)))
    val branch = ECond2(EBinOp2(">", EVar("x"), ENum2(0)), inner, sum)
    val body = EBinOp2("+", branch, sum)
    val (VCode(t), _) = eval(ELift2(ELam("x", None, body, None)))

    assert(t.freeVar.isEmpty)
    assertEquals(eval(EApp1(t, ENum(2)))._1, VNum(6))
    assertEquals(eval(EApp1(t, ENum(-2)))._1, VNum(-2))
  }

  test("lambda and fix bodies keep an uncommitted outer sum inside the function") {
    val sum = EBinOp2("+", ENum2(2), ENum2(3))
    val lambda = ELift2(ELam("x", None, EVar("a"), None))
    for fn <- List(lambda, EFix("f", lambda, Dyn)) do
      val (VCode(t), _) = eval(ELet("a", sum, fn))
      val ELet(f, definition, result) = t
      assertEquals(result, EVar(f))
      assert(definition.freeVar.isEmpty)
      assertEquals(eval(EApp1(t, ENum(0)))._1, VNum(5))
  }

  test("a captured value stays distinct from a lambda parameter with the same e-class ID") {
    val e = ELet("a", ENum2(42), ELift2(ELam("x", None, EVar("a"), None)))
    val (VCode(t), _) = eval(e)
    assertEquals(eval(EApp1(t, ENum(7)))._1, VNum(42))
  }

  test("fix keeps a captured value distinct from the recursive function") {
    val body = ELift2(ELam("x", None, EVar("a"), None))
    val e = ELet("a", ENum2(42), EFix("f", body, Dyn))
    val (VCode(t), _) = eval(e)
    assertEquals(eval(EApp1(t, ENum(7)))._1, VNum(42))
  }

  test("run uses closed code from the enclosing e-graph") {
    val sum = EBinOp2("+", EVar("a"), ENum2(1))
    val e = ELet("a", ENum2(42), ERun(sum))
    assertEquals(eval(e)._1, VNum(43))
  }

  test("run closes over an earlier read and the allocation it depends on") {
    val sum = EBinOp2("+", EVar("saved"), ENum2(1))
    val e = ELet("r", EAlloc2(ENum2(41)),
      ELet("saved", EDeref2(EVar("r")), ELift2(ERun(sum))))
    val (VCode(t), _) = eval(e)
    assert(t.freeVar.isEmpty)
    assertEquals(eval(t)._1, VNum(42))
  }

  test("run and nested run close over committed bindings used by a generated lambda") {
    val sum = EBinOp2("+", ENum2(2), ENum2(3))
    val product = EBinOp2("*", sum, ENum2(4))
    val f = ELift2(ELam("x", None, EVar("a"), None))
    val call = EApp2(EVar("f"), ENum2(1))
    for body <- List(call, ELift2(ERun(call))) do
      val e = ELet("a", product, ELet("f", f, ELift2(ERun(body))))
      val (VCode(t), _) = eval(e)
      assert(t.freeVar.isEmpty)
      assertEquals(eval(t)._1, VNum(20))
  }

  test("simplifying 1 + 0 preserves both effectful calls in f(1) + f(1 + 0)") {
    val first = EApp2(EVar("f"), ENum2(1))
    val second = EApp2(EVar("f"), EBinOp2("+", ENum2(1), ENum2(0)))
    val body = EBinOp2("+", first, second)
    val (VCode(t), _) = eval(ELift2(ELam("f", None, body, None)))

    val r = EVar("r")
    val increment = EAssign1(r, EBinOp1("+", EDeref1(r), EVar("x")))
    val f = ELam("x", None, ELet("_", increment, EDeref1(r)), None)
    val program = ELet("r", EAlloc1(ENum(0)), EApp1(t, f))
    assertEquals(eval(program)._1, VNum(3))
  }
}

class StagingSemanticsTest extends munit.FunSuite {
  test("identical allocations produce distinct references") {
    val alloc = EAlloc2(ENum2(0))
    val e = ELet("r", alloc, ELet("s", alloc,
      ELet("_", EAssign2(EVar("r"), ENum2(5)), EDeref2(EVar("s")))))
    val (VCode(t), _) = eval(e)
    assertEquals(eval(t)._1, VNum(0))
  }

  test("an unused conditional executes only the selected branch's effects") {
    val r = EVar("r")
    def increment(n: Int) = EAssign2(r, EBinOp2("+", EDeref2(r), ENum2(n)))
    def run(cond: Boolean): Value =
      val branch = ECond2(EBool2(cond), increment(1), increment(2))
      val e = ELet("r", EAlloc2(ENum2(0)), ELet("_", branch, EDeref2(r)))
      val (VCode(t), _) = eval(e)
      eval(t)._1

    assertEquals(run(true), VNum(1))
    assertEquals(run(false), VNum(2))
  }

  test("fix keeps writes during initialization and delays writes inside the lambda") {
    val r = EVar("r")
    val init = EAssign2(r, ENum2(1))
    val body = EAssign2(r, ENum2(2))
    val fn = ELift2(ELam("x", None, body, None))
    val fix = EFix("f", ELet("_", init, fn), Dyn)
    val e = ELet("r", EAlloc2(ENum2(0)), ELet("_", fix, EDeref2(r)))
    val (VCode(t), _) = eval(e)
    assertEquals(eval(t)._1, VNum(1))
  }

  test("run does not execute unrelated writes from the enclosing stage") {
    val write = EAssign2(ELift2(EVar("r")), ENum2(5))
    val e = ELet("r", EAlloc1(ENum(0)), ELet("_", write, ELift2(ERun(ENum2(42)))))
    val (VCode(t), σ) = eval(e)
    assertEquals(σ(0), VNum(0))
    val ELet(r, ELoc(0), ELet(_, rhs, result)) = t
    assertEquals(rhs, EAssign1(EVar(r), ENum(5)))
    assertEquals(result, ENum(42))
  }

  test("multiplication by zero preserves a division that can fail at runtime") {
    val division = EBinOp2("/", ENum2(1), ENum2(0))
    val (VCode(t), _) = eval(EBinOp2("*", division, ENum2(0)))
    intercept[ArithmeticException](eval(t))
  }

  test("call by name evaluates an effectful argument twice") {
    val r = EVar("r")
    val increment = ELet("_", EAssign2(r, EBinOp2("+", EDeref2(r), ENum2(1))), EDeref2(r))
    val sum = EBinOp2("+", EVar("x"), EVar("x"))
    val f = ELam("x", None, sum, None)

    def run(app: Expr): Value =
      val (VCode(t), _) = eval(ELet("r", EAlloc2(ENum2(0)), app))
      eval(t)._1

    assertEquals(run(EApp1(f, increment)), VNum(2))
    assertEquals(run(ECBNApp(f, increment)), VNum(3))
    assertEquals(run(EApp1(EBNLam("x", None, sum, None), increment)), VNum(3))
  }

  test("multiplication by zero preserves the effect of its operand") {
    val r = EVar("r")
    val write = ELet("_", EAssign2(r, ENum2(5)), EDeref2(r))
    val e = ELet("r", EAlloc2(ENum2(1)),
      ELet("_", EBinOp2("*", write, ENum2(0)), EDeref2(r)))
    val (VCode(t), _) = eval(e)
    assertEquals(eval(t)._1, VNum(5))
  }

  test("both branches reuse a reference allocated in the enclosing scope") {
    def run(condition: Boolean): Value =
      val r = EVar("r")
      val selected = ECond2(EBool2(condition), r, r)
      val e = ELet("r", EAlloc2(ENum2(0)),
        ELet("_", EAssign2(selected, ENum2(5)), EDeref2(r)))
      val (VCode(t), _) = eval(e)
      eval(t)._1

    assertEquals(run(true), VNum(5))
    assertEquals(run(false), VNum(5))
  }

  test("reify preserves read order around a nested write") {
    val r = EVar("r")
    val after = ELet("_", EAssign2(r, ENum2(5)), EDeref2(r))
    val e = ELet("r", EAlloc2(ENum2(1)), EBinOp2("-", EDeref2(r), after))
    val (VCode(t), _) = eval(e)
    assertEquals(eval(t)._1, VNum(-4))
  }

  test("reify resolves a captured outer node after simplifying its definition") {
    val e = ELet("a", EBinOp2("+", ENum2(2), ENum2(0)),
      ELift2(ELam("x", None, EBinOp2("*", EVar("x"), EVar("a")), None)))
    val (VCode(t), _) = eval(e)
    assert(t.freeVar.isEmpty)
    assertEquals(eval(EApp1(t, ENum(3)))._1, VNum(6))
  }

  test("a closure captures an earlier read without repeating it at application") {
    val r = EVar("r")
    val body = EBinOp2("-", EVar("saved"), EVar("x"))
    val f = ELift2(ELam("x", None, body, None))
    val e = ELet("r", EAlloc2(ENum2(1)),
      ELet("saved", EDeref2(r),
      ELet("f", f,
      ELet("_", EAssign2(r, ENum2(9)), EApp2(EVar("f"), ENum2(2))))))
    val (VCode(t), _) = eval(e)
    assert(t.freeVar.isEmpty)
    assertEquals(eval(t)._1, VNum(-1))
  }

  test("reify keeps equivalent branch bindings local") {
    val x = EVar("x")
    val body = ECond2(EBinOp2("==", x, ENum2(0)),
      EBinOp2("+", x, ENum2(1)), EBinOp2("+", ENum2(1), x))
    val (VCode(t), _) = eval(ELift2(ELam("x", None, body, None)))
    assert(t.freeVar.isEmpty)
    assertEquals(eval(EApp1(t, ENum(0)))._1, VNum(1))
    assertEquals(eval(EApp1(t, ENum(2)))._1, VNum(3))
  }

  test("reify preserves writes and repeated reads in order") {
    val r = EVar("r")
    val e = ELet("r", EAlloc2(ENum2(1)),
      ELet("before", EDeref2(r),
      ELet("_", EAssign2(r, ENum2(5)),
        EBinOp2("-", EDeref2(r), EVar("before")))))
    val (VCode(t), _) = eval(e)
    assertEquals(eval(t)._1, VNum(4))
  }

  test("reify shares the argument but keeps both calls") {
    val a = EBinOp2("+", ENum2(1), EVar("x"))
    val b = EBinOp2("+", EVar("x"), ENum2(1))
    val calls = EBinOp2("+", EApp2(EVar("f"), a), EApp2(EVar("f"), b))
    val e = ELift2(ELam("x", None, ELift2(ELam("f", None, calls, None)), None))
    val (VCode(ELet(_, ELam(x, _, inner, _), _)), _) = eval(e)
    val ELet(_, ELam(f, _, body, _), _) = inner
    val ELet(arg, sum, ELet(l, first, ELet(r, second, rest))) = body
    assertEquals(sum, EBinOp1("+", ENum(1), EVar(x)))
    assertEquals(first, EApp1(EVar(f), EVar(arg)))
    assertEquals(second, first)
    assertNotEquals(l, r)
    val ELet(total, rhs, result) = rest
    assertEquals(rhs, EBinOp1("+", EVar(l), EVar(r)))
    assertEquals(result, EVar(total))
  }
}

class CoreEffTest extends Base {

  val e1 = EApp2(
    ELift2(
      ELam("x", None, EBinOp2("+", EVar("x"), ELift2(ENum(1))), None)
    ),
    ELift2(ENum(41)),
  )

  val e2 = ELift2(ELam("x", None, EBinOp2("+", EVar("x"), ELift2(ENum(1))), None))

  val e3 = ELift2(ELam("y", None, EBinOp2("*", EVar("y"), ELift2(ENum(42))), None))

  val e4 = ECond(
    ELift2(EBool(true)),
    EApp2(e2, ELift2(ENum(10))),
    EApp2(e3, ELift2(ENum(20))),
    Dyn
  )

  def e5(stage: Int) = {
    // (Λs. (λx. x +ˢ 1ˢ)ˢ 5ˢ)[stage]
    val f = ESLam("s", EApp(
      ELift(ELam("x", None, EBinOp("+", EVar("x"), ELift(ENum(1), SVar("s")), SVar("s")), None), SVar("s")),
      ELift(ENum(5), SVar("s")),
      SVar("s")
    ))
    val arg = SNum(stage)
    ESApp(f, arg)
  }

  val e6 = ELetRec(
    "fact",
    EAscribe(
      ELam("n", Some(TInt), ECond1(
        EBinOp1("<=", EVar("n"), ENum(1)),
        ENum(1),
        EBinOp1("*",
          EVar("n"),
          EApp1(EVar("fact"), EBinOp1("-", EVar("n"), ENum(1)))),
      ), Some(TInt)),
      TFun(TInt, TInt)),
    EApp1(EVar("fact"), ENum(5))
  )

  val e7 = ELetRec(
    "power",
    EAscribe(
      ELam("x", Some(TInt), ELam("n", Some(TInt), ECond1(
        EBinOp1("==", EVar("n"), ENum(0)),
        ENum(1),
        EBinOp1("*",
          EVar("x"),
          EApp1(EApp1(EVar("power"), EVar("x")), EBinOp1("-", EVar("n"), ENum(1)))),
      ), Some(TInt)), Some(TInt)),
      TFun(TInt, TFun(TInt, TInt))),
    EApp1(EApp1(EVar("power"), ENum(2)), ENum(10))
  )

  def e8(body: Expr) = ELetRec(
    "power",
    EAscribe(
      ESLam("s",
        ELam("x", Some(TAt(TInt, SVar("s"))), ELam("n", Some(TInt), ECond1(
          EBinOp1("==", EVar("n"), ENum(0)),
          ELift(ENum(1), SVar("s")),
          EBinOp("*",
            EVar("x"),
            EApp1(EApp1(ESApp(EVar("power"), SVar("s")), EVar("x")), EBinOp1("-", EVar("n"), ENum(1))), SVar("s")),
        ), Some(TAt(TInt, SVar("s")))), Some(TInt))),
      TForallSt("s", TFun(TAt(TInt, SVar("s")), TFun(TInt, TAt(TInt, SVar("s")))))),
    body
  )

  /*
    def impPower[s](b: Intˢ, n: Int, result: Ref[Int]ˢ): Intˢ =
      if n == 0 then
        !ˢresult
      else
        result :=ˢ b *ˢ !ˢresult
        impPower(b, n - 1, result)
  */

  def e9(body: Expr) = ELetRec(
    "impPower",
    EAscribe(
      ESLam("s",
        ELam("b", Some(TAt(TInt, SVar("s"))),
          ELam("n", Some(TInt),
            ELam("result", Some(TAt(TRef(TInt), SVar("s"))),
              ECond1(
                EBinOp1("==", EVar("n"), ENum(0)),
                EDeref(EVar("result"), SVar("s")),
                ELet("_", EAssign(EVar("result"), EBinOp("*", EVar("b"), EDeref(EVar("result"), SVar("s")), SVar("s")), SVar("s")),
                  EApp1(EApp1(EApp1(ESApp(EVar("impPower"), SVar("s")), EVar("b")), EBinOp1("-", EVar("n"), ENum(1))), EVar("result")))),
            Some(TAt(TInt, SVar("s")))), Some(TFun(TAt(TRef(TInt), SVar("s")), TAt(TInt, SVar("s"))))), Some(TAt(TInt, SVar("s"))))),
      TForallSt("s", TFun(TAt(TInt, SVar("s")), TFun(TInt, TFun(TRef(TInt), TAt(TInt, SVar("s"))))))),
    body
  )

  val e10 = {
    val fib = EFix("fib", ELam("n", Some(TInt),
      ECond1(
        EBinOp1("<=", EVar("n"), ENum(1)),
        ENum(1),
        EBinOp1("*",
          EVar("n"),
          EApp1(EVar("fib"), EBinOp1("-", EVar("n"), ENum(1)))),
      ), Some(TInt)), Sta)
    ELet("fib", fib, EApp1(EVar("fib"), ENum(5)))
  }

  val e11 = {
    val fib = EFix("fib", ELift2(ELam("n", Some(TCode(TInt)),
      ECond2(
        EBinOp2("<=", EVar("n"), ELift2(ENum(1))),
        ELift2(ENum(1)),
        EBinOp2("*",
          EVar("n"),
          EApp2(EVar("fib"), EBinOp2("-", EVar("n"), ELift2(ENum(1))))),
      ), Some(TCode(TInt)))), Dyn)
    ELet("fib", fib, EApp2(EVar("fib"), ELift2(ENum(5))))
  }

  test("lam-app") {
    testEval(e1, "VCode(ELet(x2,ELam(x0,None,ELet(x1,EBinOp(+,EVar(x0),ENum(1),Some(SNum(1))),EVar(x1)),None),ELet(x3,EApp(EVar(x2),ENum(41),Some(SNum(1))),EVar(x3))))")

    testEval(e2, "VCode(ELet(x2,ELam(x0,None,ELet(x1,EBinOp(+,EVar(x0),ENum(1),Some(SNum(1))),EVar(x1)),None),EVar(x2)))")
  }

  test("cond") {
    testEval(e4, "VCode(ELet(x8,ECond(EBool(true),ELet(x2,ELam(x0,None,ELet(x1,EBinOp(+,EVar(x0),ENum(1),Some(SNum(1))),EVar(x1)),None),ELet(x3,EApp(EVar(x2),ENum(10),Some(SNum(1))),EVar(x3))),ELet(x6,ELam(x4,None,ELet(x5,EBinOp(*,EVar(x4),ENum(42),Some(SNum(1))),EVar(x5)),None),ELet(x7,EApp(EVar(x6),ENum(20),Some(SNum(1))),EVar(x7))),Some(SNum(1))),EVar(x8)))")
  }

  test("stage-poly") {
    testEval(e5(1), "VNum(6)")

    testEval(e5(2), "VCode(ELet(x2,ELam(x0,None,ELet(x1,EBinOp(+,EVar(x0),ENum(1),Some(SNum(1))),EVar(x1)),None),ELet(x3,EApp(EVar(x2),ENum(5),Some(SNum(1))),EVar(x3))))")

    val (VCode(e), _) = eval(e5(2))
    testEval(e, "VNum(6)")
  }

  test("rec") {
    testEval(e6, "VNum(120)")
    testEval(e7, "VNum(1024)")
  }

  test("rec-stage-poly") {
    testEval(e8(EApp1(EApp1(ESApp(EVar("power"), SNum(1)), ENum(2)), ENum(3))), "VNum(8)")

    testEval(e8(ELift2(ELam("x", Some(TCode(TInt)), EApp1(EApp1(ESApp(EVar("power"), SNum(2)), EVar("x")), ENum(3)), Some(TCode(TInt))))),
      "VCode(ELet(x3,ELam(x0,Some(TInt),ELet(x1,EBinOp(*,EVar(x0),EVar(x0),Some(SNum(1))),ELet(x2,EBinOp(*,EVar(x0),EVar(x1),Some(SNum(1))),EVar(x2))),Some(TInt)),EVar(x3)))")

    val (VCode(e), _) = eval(e8(ELift2(ELam("x", Some(TCode(TInt)), EApp1(EApp1(ESApp(EVar("power"), SNum(2)), EVar("x")), ENum(3)), Some(TCode(TInt))))))
    testEval(EApp1(e, ENum(2)), "VNum(8)")
  }

  test("rec-imp-stage-poly") {
    testEval(e9(EApp1(EApp1(EApp1(ESApp(EVar("impPower"), SNum(1)), ENum(2)), ENum(3)), EAlloc1(ENum(1)))), "VNum(8)")

    testEval(e9(ELift2(ELam("x", Some(TCode(TInt)), EApp1(EApp1(EApp1(ESApp(EVar("impPower"), SNum(2)), EVar("x")), ENum(3)), EAlloc2(ELift2(ENum(1)))), Some(TCode(TInt))))),
      "VCode(ELet(x12,ELam(x0,Some(TInt),ELet(x1,EAlloc(ENum(1),Some(SNum(1))),ELet(x2,EDeref(EVar(x1),Some(SNum(1))),ELet(x3,EBinOp(*,EVar(x0),EVar(x2),Some(SNum(1))),ELet(x4,EAssign(EVar(x1),EVar(x3),Some(SNum(1))),ELet(x5,EDeref(EVar(x1),Some(SNum(1))),ELet(x6,EBinOp(*,EVar(x0),EVar(x5),Some(SNum(1))),ELet(x7,EAssign(EVar(x1),EVar(x6),Some(SNum(1))),ELet(x8,EDeref(EVar(x1),Some(SNum(1))),ELet(x9,EBinOp(*,EVar(x0),EVar(x8),Some(SNum(1))),ELet(x10,EAssign(EVar(x1),EVar(x9),Some(SNum(1))),ELet(x11,EDeref(EVar(x1),Some(SNum(1))),EVar(x11)))))))))))),Some(TInt)),EVar(x12)))")

    val (VCode(e), _) = eval(e9(ELift2(ELam("x", Some(TCode(TInt)), EApp1(EApp1(EApp1(ESApp(EVar("impPower"), SNum(2)), EVar("x")), ENum(3)), EAlloc2(ELift2(ENum(1)))), Some(TCode(TInt))))))
    testEval(EApp1(e, ENum(2)), "VNum(8)")
  }

  test("a static result can discard unused pure e-graph nodes") {
    val sum = EBinOp2("+", ENum2(1), ENum2(2))
    for rhs <- List(ENum2(0), sum) do
      assertEquals(eval(ELet("x", rhs, ENum(10)))._1, VNum(10))
  }

  test("a static result cannot discard a reflected allocation") {
    val alloc = EAlloc2(ENum2(0))
    intercept[MatchError](eval(ELet("x", alloc, ENum(10))))
  }

  test("fix") {
    testEval(e10, "VNum(120)")
  }

  test("fix-second-stage") {
    testEval(e11,
      "VCode(ELet(x8,EFix(f0,ELet(x7,ELam(x1,Some(TInt),ELet(x2,EBinOp(<=,EVar(x1),ENum(1),Some(SNum(1))),ELet(x6,ECond(EVar(x2),ENum(1),ELet(x3,EBinOp(-,EVar(x1),ENum(1),Some(SNum(1))),ELet(x4,EApp(EVar(f0),EVar(x3),Some(SNum(1))),ELet(x5,EBinOp(*,EVar(x1),EVar(x4),Some(SNum(1))),EVar(x5)))),Some(SNum(1))),EVar(x6))),Some(TInt)),EVar(x7)),Some(SNum(1))),ELet(x9,EApp(EVar(x8),ENum(5),Some(SNum(1))),EVar(x9))))")

    val (VCode(e), _) = eval(e11)
    testEval(e, "VNum(120)")
  }

  test("lift-loc") {
    val e = ELift2(EAlloc1(ENum(42)))
    testEval(e, "VCode(ELet(x0,ELoc(0),EVar(x0)))")
  }

  test("lift-curry-lam") {
    val e = ELift2(ELam("x", None, ELift2(ELam("y", None, EBinOp2("+", EVar("x"), EVar("y")), None)), None))
    val exp = """
    VCode(ELet(x4,
      ELam(x0,None,
        ELet(x3,
          ELam(x1,None,
            ELet(x2,EBinOp(+,EVar(x0),EVar(x1),Some(SNum(1))),EVar(x2)),None),
        EVar(x3)),None),
      EVar(x4)))
    """.stripMargin.replaceAll("\n", "").replaceAll(" ", "")
    testEval(e, exp)
  }

  test("run") {
    testEval(ENum(1), "VNum(1)")

    testEval(ERun(ELift2(ENum(1))), "VNum(1)")

    val e1 =
      ELift2(ELam("x", None, EBinOp2("+", EVar("x"), ELift2(ENum(1))), None))

    testEval(
      e1,
      "VCode(ELet(x2,ELam(x0,None,ELet(x1,EBinOp(+,EVar(x0),ENum(1),Some(SNum(1))),EVar(x1)),None),EVar(x2)))"
    )

    testEval(
      ERun(e1),
      "VClo(x0,None,ELet(x1,EBinOp(+,EVar(x0),ENum(1),Some(SNum(1))),EVar(x1)),None,Map(),Map())"
    )

    val e2 = ELet(
      "y",
      ELift2(ELam("x", None, EBinOp2("+", EVar("x"), ELift2(ENum(1))), None)),
      EApp2(EVar("y"), ELift2(ENum(1)))
    )

    testEval(
      e2,
      "VCode(ELet(x2,ELam(x0,None,ELet(x1,EBinOp(+,EVar(x0),ENum(1),Some(SNum(1))),EVar(x1)),None),ELet(x3,EApp(EVar(x2),ENum(1),Some(SNum(1))),EVar(x3))))"
    )

    testEval(
      ERun(e2),
      "VNum(2)"
    )

    val e3 = EDeref1(ERun(ELift2(EAlloc1(ENum(1)))))

    testEval(
      e3,
      "VNum(1)"
    )
  }
}
