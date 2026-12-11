package instar.typing

import munit.FunSuite
import instar.interp.{eval, Value, Opt}
import instar.parser.{parse, parseType}
import instar.pretty
import instar.syntax.*
import Expr.*
import Type.*
import StageConstraints.*

class TypePolymorphismTest extends FunSuite:
  test("type application instantiates a polymorphic identity") {
    val typed = elaborate(parse("(tfun[T] => fun(x: T) => x)[Int](7)"))
    assertEquals(pretty.expr(typed), "(tfun[$s0] => fun(x: $s0): $s0 => x)[Int] 7")
    assertEquals(typed.ty, Some(TInt))
    Opt.disableAll
    assertEquals(eval(typed)._1, Value.VNum(7))
  }

  test("type application retains its latent effect") {
    val typed = elaborate(parse("(tfun[T] => lift[2](1): forall[T] =>[2] Int@2)[Int]"))
    assertEquals(pretty.expr(typed), "(tfun[$s0] => lift[2](1))[Int]")
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    assert(Nil.implyStEq(typed.effect, Dyn))
    Opt.disableAll
    assertEquals(eval(ERun(typed))._1, Value.VNum(1))
  }

  test("type instantiation preserves free stages under a shadowed stage binder") {
    val typed = elaborate(parse("sfun[s] => (tfun[T] => sfun[s] => fun(x: T) => x)[Int@s]"))
    assertEquals(pretty.expr(typed),
      "sfun[$s0] => (tfun[$s1] => sfun[$s2] => fun(x: $s1): $s1 => x)[Int @ $s0]")
    assert(Nil.implyTyEq(typed.ty.get, parseType("forall[s]. forall[t]. Int@s -> Int@s")))
  }

  test("type instantiation avoids capturing a shadowed type binder") {
    val typed = elaborate(parse("tfun[T] => (tfun[U] => tfun[T] => fun(x: U) => x)[T]"))
    assertEquals(pretty.expr(typed),
      "tfun[$s0] => (tfun[$s1, $s2] => fun(x: $s1): $s1 => x)[$s0]")
    assert(Nil.implyTyEq(typed.ty.get, parseType("forall[T]. forall[V]. T -> T")))
  }

  test("a shadowing type lambda preserves the outer parameter type") {
    val src = "let f = tfun[A] => fun(x: A) => tfun[A] => x in f[Int](42)[Bool]"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "let f[$s0] (x: $s0)[$s1]: forall[$s1]. $s0 = x in (f[Int] 42)[Bool]")
    assertEquals(typed.ty, Some(TInt))
    val checked = typeCheck(typed)
    assertEquals(checked.ty, Some(TInt))
    assertEquals(eval(checked)._1, Value.VNum(42))
  }

class TypePolymorphismNegativeTest extends FunSuite:
  test("type variables must be bound") {
    intercept[TypeException] { elaborate(parse("fun(x: T) => x")) }
  }

  test("type application cannot conceal a dynamic effect") {
    intercept[TypeException] { elaborate(parse("let x = (tfun[T] => lift[2](1))[Int] in 0")) }
  }
