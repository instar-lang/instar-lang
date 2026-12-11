package instar.typing

import munit.FunSuite
import instar.interp.{eval, Value, Opt}
import instar.parser.parse
import instar.pretty
import instar.syntax.*
import Expr.*
import Type.*

class AlgebraicDataTypeTest extends FunSuite:
  test("constructor fields are checked against instantiated types") {
    val typed = elaborate(parse("type Box[A] = MkBox(A) in let b = MkBox[Int@2](1) in match b with | MkBox(x) => x"))
    assertEquals(pretty.expr(typed),
      "type Box[A] = MkBox(A) in let b = MkBox[Int @ 2](lift[2](1)) in match b with | MkBox(x) => x")
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    Opt.disableAll
    assertEquals(eval(ERun(typed))._1, Value.VNum(1))
  }

  test("a constructor name resolves to the innermost type definition") {
    val src = "type Outer = Mk(Int) in type Inner = Mk(Bool) in match Mk(true) with | Mk(x) => x"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), src)
    assertEquals(typed.ty, Some(TBool))
  }

  test("recursive ADT constructors carry their instantiation") {
    val typed = elaborate(parse("type List[A] = Nil | Cons(A, List[A]) in let xs = Cons[Int](1, Cons[Int](2, Nil[Int])) in match xs with | Cons(x, rest) => x + 1"))
    assertEquals(pretty.expr(typed),
      "type List[A] = Nil | Cons(A, List[A]) in let xs = Cons[Int](1, Cons[Int](2, Nil[Int])) in match xs with | Cons(x, rest) => x + 1")
    assertEquals(typed.ty, Some(TInt))
    Opt.disableAll
    assertEquals(eval(typed)._1, Value.VNum(2))
  }

  test("matching checks later branches against the first branch type") {
    val typed = elaborate(parse("type Choice = Left | Right in match Left with | Left => lift[2](1) | Right => 2"))
    assertEquals(pretty.expr(typed),
      "type Choice = Left | Right in match Left with | Left => lift[2](1) | Right => lift[2](2)")
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    Opt.disableAll
    assertEquals(eval(ERun(typed))._1, Value.VNum(1))
  }

  test("ADT parameters can include both types and stages") {
    val typed = elaborate(parse("sfun[s] => type Box[A, t] = MkBox(A@t) in fun(x: Int@s) => match MkBox[Int, s](x) with | MkBox(y) => y"))
    assertEquals(pretty.expr(typed),
      "sfun[$s0] => type Box[A, t] = MkBox(A @ t) in fun(x: Int @ $s0): Int @ $s0 => match MkBox[Int, $s0](x) with | MkBox(y) => y")
  }

  test("stage binder freshening traverses ADT declarations") {
    val typed = elaborate(parse("sfun[s] => sfun[s] => type Box = MkBox(Int@s) in fun(x: Int@s) => match (MkBox(x): Box) with | MkBox(y) => y"))
    assertEquals(pretty.expr(typed),
      "sfun[$s0, $s1] => type Box = MkBox(Int @ $s1) in fun(x: Int @ $s1): Int @ $s1 => match MkBox(x) with | MkBox(y) => y")
  }

  test("core checks a polymorphic function that constructs and matches an ADT") {
    val src = """
      type Box[A] = MkBox(A) in
      let box = tfun[T] => fun(x: T) => MkBox[T](x) in
      match box[Int](7)@1 with | MkBox(x) => x
    """
    val typed = typeCheck(parse(src))
    assertEquals(typed.ty, Some(TInt))
    assertEquals(typed.effect, Pure)
    assertEquals(eval(typed)._1, Value.VNum(7))
  }

  test("core rechecks printed constructor instantiations and match branches") {
    val typed = elaborate(parse("""
      type Option[A] = None | Some(A) in
      let x = Some[Int@2](3) in
      match x with | Some(n) => n | None => 0
    """))
    assertEquals(pretty.expr(typed),
      "type Option[A] = None | Some(A) in let x = Some[Int @ 2](lift[2](3)) in match x with | Some(n) => n | None => lift[2](0)")
    val checked = typeCheck(parse(pretty.expr(typed)))
    assertEquals(checked.ty, Some(TInt.at(Dyn)))
    assertEquals(checked.effect, CodeGen)
    assertEquals(eval(ERun(checked))._1, Value.VNum(3))
  }

class AlgebraicDataTypeNegativeTest extends FunSuite:
  test("a local data type cannot escape its declaration") {
    val src = "let x = (type Box = Mk(Int) in Mk(0)) in type Box = Mk(Bool) in match x with | Mk(b) => b"
    intercept[TypeException] { elaborate(parse(src)) }
    intercept[TypeException] { typeCheck(parse(src)) }
  }

  test("constructor names must be bound") {
    intercept[TypeException] { elaborate(parse("MkUnknown(1)")) }
  }

  test("constructors require the right owner and number of fields") {
    intercept[TypeException] { elaborate(parse("type Box = MkBox(Int) in MkBox")) }
    intercept[TypeException] { elaborate(parse("type A = MkA in type B = MkB in (MkA: B)")) }
    intercept[TypeException] { elaborate(parse("type Box = MkBox(Int) in MkBox(true)")) }
  }

  test("ADT arguments must have the right arity and kind") {
    intercept[TypeException] { elaborate(parse("type Box[A] = MkBox(A) in fun(x: Box[Int, Bool]) => x")) }
    intercept[TypeException] { elaborate(parse("type Box[A] = MkBox(A) in fun(x: Box[1]) => x")) }
    intercept[TypeException] { elaborate(parse("type Box[s] = MkBox(Int@s) in fun(x: Box[Int]) => x")) }
  }

  test("constructor instantiation requires the declared type and stage arguments") {
    intercept[TypeException] { elaborate(parse("type Box[A] = MkBox(A) in (MkBox(3): Box[Int])")) }
    intercept[TypeException] { elaborate(parse("type Box[A] = MkBox(A) in MkBox[1](3)")) }
    intercept[TypeException] { elaborate(parse("type Box[s] = MkBox(Int@s) in MkBox[Int](3)")) }
    intercept[TypeException] { elaborate(parse("type Box[A] = MkBox(A) in MkBox[Int, Int](3)")) }
    intercept[TypeException] { elaborate(parse("type Box[A] = MkBox(A) in MkBox[Bool](3)")) }
  }

  test("ADT parameters have their own scope") {
    intercept[TypeException] {
      elaborate(parse("sfun[s: s <= 1] => type Box[s] = MkBox((Int@s ->[2] Int@s)@s) in 0"))
    }
  }

  test("matching requires a data value and valid patterns") {
    intercept[TypeException] { elaborate(parse("type Box = MkBox(Int) in match 1 with | MkBox(x) => x")) }
    intercept[TypeException] { elaborate(parse("type Box = MkBox(Int) in match MkBox(1) with | MkBox => 0")) }
    intercept[TypeException] { elaborate(parse("type A = MkA in type B = MkB in match MkA with | MkB => 0")) }
  }

  test("constructor fields cannot conceal a dynamic effect") {
    intercept[TypeException] { elaborate(parse("type Box[A] = MkBox(A) in let x = MkBox[Int@2](1) in 0")) }
  }

  test("core requires exact types for constructor fields and match branches") {
    intercept[TypeException] {
      typeCheck(parse("type Box[A] = MkBox(A) in MkBox[Int@2](1)"))
    }
    intercept[TypeException] {
      typeCheck(parse("type Choice = Left | Right in match Left with | Left => lift[2](1) | Right => 2"))
    }
  }
