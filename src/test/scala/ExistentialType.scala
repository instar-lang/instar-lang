package instar.typing

import munit.FunSuite
import instar.interp.{eval, Value}
import instar.parser.{parse, parseType}
import instar.pretty
import instar.syntax.*
import Expr.*
import Type.*
import StageConstraints.*

class ExistentialTypeTest extends FunSuite:
  test("an existential package carries state and an operation on that state") {
    val src = """
      type State[S] = MkState(S, S -> Int) in
      type Counter = MkCounter(exists[S]. State[S]) in
      let counter = MkCounter(pack [Int, MkState[Int](41, fun(n: Int) => n + 1)]) in
      match counter with | MkCounter(p) =>
        unpack [T, repr] = p in match repr with | MkState(state, read) => read(state)
    """
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "type State[S] = MkState(S, S -> Int) in type Counter = MkCounter(exists[S]. State[S]) in " +
      "let counter = MkCounter(pack [Int, MkState[Int](41, fun(n: Int): Int => n + 1)]) in " +
      "match counter with | MkCounter(p) => unpack [$s0, repr] = p in match repr with | MkState(state, read) => read state")
    val checked = typeCheck(typed)
    assertEquals(checked.ty, Some(TInt))
    assertEquals(eval(checked)._1, Value.VNum(42))
  }

  test("a package ascription survives elaboration and its payload contributes its effect") {
    val src = "unpack [T, x] = (pack [Bool, 3] : exists[S]. Int@2) in x"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "unpack [$s0, x] = (pack [Bool, lift[2](3)] : exists[S]. Int @ 2) in x")
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    assertEquals(typed.effect, CodeGen)
    val checked = typeCheck(typed)
    assertEquals(checked.effect, CodeGen)
    assertEquals(eval(ERun(checked))._1, Value.VNum(3))
  }

  test("core opens and repacks an abstract witness") {
    val src = """
      let p = (pack [Int, 42] : exists[A]. A) in
      unpack [T, x] = p in (pack [T, x] : exists[B]. B)
    """
    val checked = typeCheck(parse(src))
    assert(Nil.implyTyEq(checked.ty.get, parseType("exists[S]. S")))
    assertEquals(eval(checked)._1, Value.VPack(Value.VNum(42)))
  }

class ExistentialTypeNegativeTest extends FunSuite:
  test("pack requires a well-formed existential type, witness and matching payload") {
    intercept[TypeException] { elaborate(parse("pack [Int, 1]")) }
    intercept[TypeException] { elaborate(parse("(pack [Int, 1] : Int)")) }
    intercept[TypeException] { elaborate(parse("(pack [T, 1] : exists[S]. Int)")) }
    intercept[TypeException] { elaborate(parse("(pack [Int, true] : exists[S]. S)")) }
    intercept[TypeException] { elaborate(parse("(pack [Int, 1] : (exists[S]. S)@2)")) }
    intercept[TypeException] { typeCheck(parse("(pack [Int, 1] : exists[S]. Int@2)")) }
  }

  test("unpack keeps its witness abstract and local to its body") {
    intercept[TypeException] { elaborate(parse("unpack [S, x] = 1 in 0")) }
    val p = "(pack [Int, 42] : exists[A]. A)"
    intercept[TypeException] { elaborate(parse(s"unpack [T, x] = $p in x + 1")) }
    intercept[TypeException] { elaborate(parse(s"unpack [T, x] = $p in fun(i: Int) => x")) }
    intercept[TypeException] { elaborate(parse(s"unpack [T, x] = $p in unpack [T, y] = $p in (x: T)")) }
    intercept[TypeException] { elaborate(parse("unpack [T, x] = (pack [Int, 1] : exists[S]. Int@2) in 0")) }
  }
