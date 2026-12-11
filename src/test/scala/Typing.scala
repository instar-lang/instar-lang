package instar.typing

import munit.IgnoreSuite
import munit.FunSuite

import instar.Config.Mode
import instar.interp.Value
import instar.parser.parse
import instar.pretty
import instar.syntax.*
import instar.syntax.given
import Expr.*
import Stage.*
import StageConstraints.*
import Type.*

@IgnoreSuite
class Fixme extends FunSuite:
  test("multiple stage vars") {
    {
      val str = """
        let f[s1, s2] = fun@s1(x: Int @ s2) => x in
        f[2, 2]
      """
      val checked = elaborate(parse(str))
      assert(Nil.implyTyEq(checked.ty.get, TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn)))
    }
    {
      val str = """
        let f[s1] [s2] = fun@s1(x: Int @ s2) => x in
        f[1][1]
      """
      val checked = elaborate(parse(str))
      assert(Nil.implyTyEq(checked.ty.get, TFun(TInt, TInt).at()))
    }
  }

  test("elaboration - stage var") {
    val expr = """let add[s] (x: Int@s) (y: Int) = x + y in add"""
    val inferred = elaborate(parse(expr))
    // Currently it fails to infer/elab.
    // Possible result 1: x +@s lift[s](y)
    // Possible result 2: add[s, s=1] (x: Int@s) (y: Int) = x +@1 y
    // Which one is better? The former is more general, and does not
    // restrict the instantiation of `s`.
    println(inferred.ty.get)
  }

class TypingTest extends FunSuite:
  test("Code and explicit stage annotations have equivalent meanings") {
    val code = instar.parser.parseType("Code[Int@1 -> Int@2]")
    val annotated = instar.parser.parseType("(Int@2 -> Int@2)@2")
    assertEquals(code, annotated)
    assert(Nil.implyTyEq(code, annotated))
  }

  test("Code recursively interprets nested type annotations at stage 2") {
    val code = instar.parser.parseType("Code[(Int@1 -> Ref[Int@1])@1 -> Int@1]")
    val annotated = instar.parser.parseType("((Int@2 -> Ref[Int@2]@2)@2 -> Int@2)@2")
    assert(Nil.implyTyEq(code, annotated))
    assert(Nil.implyTyEq(instar.parser.parseType("Code[Code[Int@1 -> Int@1]]"),
      instar.parser.parseType("(Int@2 -> Int@2)@2")))
  }

  test("stage-poly function") {
    val str1 = "(let f[s] = fun@s(x: Int @ s) => x in let g[s] = f[s] in fun(unit: Unit) => g[2]) (())"
    val checked1 = elaborate(parse(str1))
    assert(Nil.implyTyEq(checked1.ty.get, TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn)))
    val str2 = """
      let f[s] = fun@s(x: Int @ s) => x in
      let g[s] = f[s] in
      g[1]
    """
    val checked2 = elaborate(parse(str2))
    assert(Nil.implyTyEq(checked2.ty.get, TFun(TInt, TInt).at()))
  }

  test("infer resolves omitted first-stage markers") {
    val typed = elaborate(parse("let inc = fun(x: Int): Int => x + 1 in inc(41)"))

    assert(Nil.implyTyEq(typed.ty.get, TInt.at()))
    assertEquals(pretty.expr(typed),
      "let inc (x: Int): Int = x + 1 in inc 41")
  }

  test("ascription fills in the lambda result type") {
    val checked = elaborate(parse("((fun(x: Int) => x): Int -> Int)"))

    assert(Nil.implyTyEq(checked.ty.get, TFun(TInt, TInt).at()))
    assertEquals(pretty.expr(checked),
      "fun(x: Int): Int => x")
  }

  test("infer instantiates stage-polymorphic expressions") {
    val typed = elaborate(parse("(sfun[s] => lift[s](fun(x: Int @ s): Int @ s => x))[2]"))
    assert(Nil.implyTyEq(typed.ty.get, TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn)))
    val inst = typed.asInstanceOf[ESApp]
    assertEquals(inst.st, SNum(2))
  }

  test("infer handles annotated letrec from parser output") {
    val src = """
      letrec fact: Int -> Int =
        fun(n: Int): Int => if n <= 1 then 1 else n * fact(n - 1)
      in fact(5)
    """
    val typed = elaborate(parse(src))
    assert(Nil.implyTyEq(typed.ty.get, TInt.at()))
    assertEquals(pretty.expr(typed),
      "letrec fact (n: Int): Int = if n <= 1 then 1 else n * fact (n - 1) in fact 5")
  }

  test("infer handles fix with an explicitly annotated recursive binder") {
    val src =
      "fix fib: Int -> Int. fun(n: Int) => if n <= 1 then 1 else n * fib(n - 1)"

    val typed = elaborate(parse(src))
    assert(Nil.implyTyEq(typed.ty.get, TFun(TInt, TInt).at()))
    assertEquals(pretty.expr(typed),
      "letrec fib (n: Int): Int = if n <= 1 then 1 else n * fib (n - 1) in fib")
  }

  test("ascription treats forall stage binders up to alpha-renaming") {
    val src = "fun(x: forall[a]. Int @ a): forall[a]. Int @ a => x"
    val expected =
      TFun(
        TForallSt("b", TAt(TInt, SVar("b"))),
        TForallSt("c", TAt(TInt, SVar("c"))),
      )

    assert(Nil.implyTyEq(elaborate(parse(src)).ty.get, expected))
    val checked = elaborate(parse(s"(($src): (forall[b]. Int @ b) -> (forall[c]. Int @ c))"))
    assert(Nil.implyTyEq(checked.ty.get, expected.at()))
    }

  test("stage poly add") {
    val expr = "(let add[s] (x: Int @ s) (y: Int @ s) = x +@s y in fun(unit: Unit) => add[2] (lift[2](2)) (lift[2](3))) (())"
    val inferred = elaborate(parse(expr))
    assert(Nil.implyTyEq(inferred.ty.get, TInt.at(Dyn)))
  }

  test("quantified constraints are compared up to alpha-renaming and entailment") {
    val ty = instar.parser.parseType("forall[s: 1 <= s, s <= 2]. Int@s")
    val expected = instar.parser.parseType("forall[t]. Int@t")
    assert(Nil.implyTyEq(ty, expected))
    assert(!Nil.implyTyEq(instar.parser.parseType("forall[s: 2 <= s]. Int@s"), expected))
  }

class ElabTest extends FunSuite:
  private def run(src: String): Value =
    val elaborated = elaborate(parse(src))
    val checked = typeCheck(elaborated)
    assert(Nil.implyTyEq(checked.ty.get, elaborated.ty.get))
    assert(Nil.implyStEq(checked.effect, elaborated.effect))
    instar.interp.eval(checked)._1

  test("application uses the parsed expansion of Code") {
    val src = "fun(f: Code[Int@1 -> Int@2]) => f(1)"
    val parsed = parse(src)
    val typed = elaborate(parsed)
    assertEquals(pretty.expr(parsed),
      "fun(f: (Int @ 2 -> Int @ 2) @ 2) => f 1")
    assertEquals(pretty.expr(typed),
      "fun(f: (Int @ 2 -> Int @ 2) @ 2): Int @ 2 => f (lift[2](1))@2")
    assert(Nil.implyTyEq(typed.ty.get,
      TFun(TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn), TInt.at(Dyn), Dyn)))
    assertEquals(run(s"run(($src)(fun@2(x: Int@2) => x))"), Value.VNum(1))
  }

  test("stage substitution preserves expanded Code and atomic stages") {
    {
      val src = "sfun[s] => fun(f: Code[Int@s -> Int@s]) => f(1)"
      assertEquals(pretty.expr(elaborate(parse(src))),
        "sfun[$s0] => fun(f: (Int @ 2 -> Int @ 2) @ 2): Int @ 2 => f (lift[2](1))@2")
      assertEquals(run(s"run(($src)[1](fun@2(x: Int@2) => x))"), Value.VNum(1))
      assertEquals(run(s"run(($src)[2](fun@2(x: Int@2) => x))"), Value.VNum(1))
    }
    {
      val src = "(sfun[s] => lift[s](1))[1]"
      val typed = elaborate(parse(src))
      assertEquals(typed.ty, Some(TAt(TInt, Sta)))
      assertEquals(pretty.expr(typed), "(sfun[$s0] => lift[$s0](1))[1]")
      assertEquals(run(src), Value.VNum(1))
    }
    {
      val src = "(sfun[s] => lift[s](1))[2]"
      val typed = elaborate(parse(src))
      assertEquals(typed.ty, Some(TAt(TInt, Dyn)))
      assertEquals(pretty.expr(typed), "(sfun[$s0] => lift[$s0](1))[2]")
      assertEquals(run(s"run($src)"), Value.VNum(1))
    }
    {
      val src = "(sfun[a, b] => lift[a](1))[2]"
      val typed = elaborate(parse(src))
      assert(Nil.implyTyEq(typed.ty.get, TForallSt("b", TAt(TInt, Dyn), Nil, Dyn)))
      assertEquals(pretty.expr(typed), "(sfun[$s0, $s1] => lift[$s0](1))[2]")
      assertEquals(run(s"run(($src)[1])"), Value.VNum(1))
    }
  }

  test("checking converts the elaborated term directly") {
    val typed = elaborate(parse("(1: Int@2)"))
    assert(Nil.implyTyEq(typed.ty.get, TInt.at(Dyn)))
    assertEquals(pretty.expr(typed),
      "lift[2](1)")
    assertEquals(run("run((1: Int@2))"), Value.VNum(1))
  }

  test("explicit function lifting preserves its component types") {
    val typed = elaborate(parse("lift[2](fun(x: Int@2) => x)"))
    assertEquals(pretty.expr(typed), "fun@2(x: Int @ 2): Int @ 2 => x")
    assert(Nil.implyTyEq(typed.ty.get, TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn)))
    assertEquals(run("run(lift[2](fun(x: Int@2) => x))(3)"), Value.VNum(3))
  }

  test("symbolic lifting preserves concrete component stages") {
    val src = "sfun[a] => lift[a](fun(x: Code[Int]) => x)"
    val typed = elaborate(parse(src))
    assert(Nil.implyTyEq(typed.ty.get,
      TForallSt("a", TFun(TInt.at(Dyn), TInt.at(Dyn)).at(SVar("a")), Nil, SVar("a"))))
    assertEquals(pretty.expr(typed),
      "sfun[$s0] => fun@$s0(x: Int @ 2): Int @ 2 => x")
    assertEquals(run(s"run(($src)[1](3))"), Value.VNum(3))
    assertEquals(run(s"run(($src)[2])(3)"), Value.VNum(3))
  }

  test("let preserves its body type") {
    {
      val typed = elaborate(parse("let x = 1 in lift[2](2)"))
      assert(Nil.implyTyEq(typed.ty.get, TInt.at(Dyn)))
      assertEquals(pretty.expr(typed),
        "let x = 1 in lift[2](2)")
      assertEquals(run("run(let x = 1 in lift[2](2))"), Value.VNum(2))
    }
    {
      val typed = elaborate(parse("let x = 1 in 2"))
      assertEquals(typed.ty, Some(TInt.at(Sta)))
      assertEquals(pretty.expr(typed),
      "let x = 1 in 2")
      assertEquals(run("let x = 1 in 2"), Value.VNum(2))
    }
  }

  test("explicit dynamic conditionals check the else branch") {
    val src = "if@2 lift[2](true) then lift[2](1) else 2"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), "if@2 lift[2](true) then lift[2](1) else lift[2](2)")
    assertEquals(run(s"run($src)"), Value.VNum(1))
  }

  test("conditionals preserve a common function base type") {
    val src = "if true then fun@2(x: Code[Int]) => x else fun(x: Code[Int]) => x"
    val typed = elaborate(parse(src))
    assert(Nil.implyTyEq(typed.ty.get, TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn)))
    assertEquals(pretty.expr(typed),
      "if true then fun@2(x: Int @ 2): Int @ 2 => x else let $s0 (x: Int @ 2): Int @ 2 = x in fun@2($s1: Int @ 2): Int @ 2 => $s0 $s1")
    assertEquals(run(s"run(($src)(3))"), Value.VNum(3))
  }

  test("arrays elaborate at the stage of the array") {
    val src = "let a = alloc(lift[2](2), lift[2](0.0)) in let u = set(a, 1, 3.5) in get(a, 1)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "let a = alloc@2(lift[2](2), lift[2](0.0)) in let u = set@2(a, lift[2](1), lift[2](3.5)) in get@2(a, lift[2](1))")
    assertEquals(typed.ty, Some(TFloat.at(Dyn)))
    assertEquals(typed.effect, CodeGen)
    assertEquals(run(s"run($src)"), Value.VFloat(3.5))
  }

  test("a static array can hold dynamic elements") {
    val src = "let a = alloc(2, lift[2](3)) in get(a, len(a) - 1)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), src)
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    assertEquals(run(s"run($src)"), Value.VNum(3))
  }

  test("array length at a polymorphic stage") {
    val src = "sfun[s] => len(alloc@s(3, lift[s](0)))"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), "sfun[$s0] => len@$s0(alloc@$s0(lift[$s0](3), lift[$s0](0)))")
    assertEquals(run(s"($src)[1]"), Value.VNum(3))
    assertEquals(run(s"run(($src)[2])"), Value.VNum(3))
  }

  test("floating-point arithmetic and conversion") {
    val src = "let x: Float = toFloat(3) in -x + 2.5 * 4.0 / 2.0 - 0.5"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), "let x = toFloat(3) in - x + 2.5 * 4.0 / 2.0 - 0.5")
    assertEquals(typed.ty, Some(TFloat))
    assertEquals(run(src), Value.VFloat(1.5))
  }

  test("staged floating-point arithmetic and comparison") {
    val src = "toFloat(lift[2](3)) + 0.5 >= 3.0"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), "toFloat@2(lift[2](3)) +@2 lift[2](0.5) >=@2 lift[2](3.0)")
    assertEquals(typed.ty, Some(TBool.at(Dyn)))
    assertEquals(run(s"run($src)"), Value.VBool(true))
  }

  test("core checks explicitly staged floating-point operations") {
    val typed = typeCheck(parse("run(-@2 toFloat@2(lift[2](3)))"))
    assertEquals(typed.ty, Some(TFloat))
    assertEquals(instar.interp.eval(typed)._1, Value.VFloat(-3.0))
  }

  test("arithmetic operation") {
    {
      val src = "lift[2](1) + 2"
      val typed = elaborate(parse(src))
      assertEquals(typed.ty, Some(TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "lift[2](1) +@2 lift[2](2)")
      assertEquals(run(s"run($src)"), Value.VNum(3))
    }
    {
      val src = "let add[s](x: Int@s)(y: Int) = x + y in add[1](2)(3)"
      val typed = elaborate(parse(src))
      assertEquals(pretty.expr(typed),
      "let add[$s0] (x: Int @ $s0) (y: Int): Int ->[((1 | (1 | case($s0, 1, 2))) | $s0)] Int @ $s0 = x +@$s0 lift[$s0](y) in add[1] 2 3")
      assertEquals(run(src), Value.VNum(5))
    }
    {
      val src = "sfun[a, b: b <= a] => fun(x: Int@a) => fun(y: Int@b) => x + y"
      val typed = elaborate(parse(src))
      assertEquals(pretty.expr(typed),
        "sfun[$s0] => sfun[$s1: $s1 <= $s0] => fun(x: Int @ $s0): Int @ $s1 ->[((1 | (1 | case($s0, 1, case($s1, 2, 1)))) | $s0)] Int @ $s0 => fun(y: Int @ $s1): Int @ $s0 => x +@$s0 lift[$s0](y)")
    }
    {
      val src = "(let add[a, b: a <= b](x: Int@a)(y: Int@b) = (x: Int@b) + y in add[1, 2](2)(3))"
      val typed = elaborate(parse(src))
      assertEquals(pretty.expr(typed),
      "let add[$s0, $s1: $s0 <= $s1] (x: Int @ $s0) (y: Int @ $s1): Int @ $s1 ->[(((1 | case($s1, 1, case($s0, 2, 1))) | 1) | $s1)] Int @ $s1 = lift[$s1](x) +@$s1 y in add[1, 2] 2 (lift[2](3))")
      assertEquals(run(s"run($src)"), Value.VNum(5))
    }
  }

  test("conditionals") {
    {
      val src = "if false then lift[2](1) else 2"
      val typed = elaborate(parse(src))
      assertEquals(typed.ty, Some(TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "if false then lift[2](1) else lift[2](2)")
      assertEquals(run(s"run($src)"), Value.VNum(2))
    }
    {
      val src = "if lift[2](true) then (1: Int@2) else 2"
      val typed = elaborate(parse(src))
      assertEquals(pretty.expr(typed), "if@2 lift[2](true) then lift[2](1) else lift[2](2)")
      assertEquals(run(s"run($src)"), Value.VNum(1))
    }
    {
      val src = "let choose[s](b: Bool@s) = if b then (1: Int@s) else 2 in choose[1](true)"
      val typed = elaborate(parse(src))
      assertEquals(pretty.expr(typed),
        "let choose[$s0] (b: Bool @ $s0): Int @ $s0 = if@$s0 b then lift[$s0](1) else lift[$s0](2) in choose[1] true")
      assertEquals(run(src), Value.VNum(1))
    }
    {
      val src = "sfun[a, b, c: a <= b, c <= b] => fun(p: Bool@a) => fun(x: Int@b) => fun(y: Int@c) => if p then x else y"
      val typed = elaborate(parse(src))
      assertEquals(pretty.expr(typed),
      "sfun[$s0] => sfun[$s1] => sfun[$s2: $s0 <= $s1, $s2 <= $s1] => fun(p: Bool @ $s0): Int @ $s1 -> Int @ $s2 ->[((1 | (1 | case($s1, 1, case($s2, 2, 1)))) | $s0)] Int @ $s1 => fun(x: Int @ $s1): Int @ $s2 ->[((1 | (1 | case($s1, 1, case($s2, 2, 1)))) | $s0)] Int @ $s1 => fun(y: Int @ $s2): Int @ $s1 => if@$s0 p then x else lift[$s1](y)")
    }
  }

  test("checking lifts the arithmetic result after inferring its stage") {
    val typed = elaborate(parse("(1 + 2: Int@2)"))
    assertEquals(pretty.expr(typed), "lift[2](1 + 2)")
    assertEquals(run("run((1 + 2: Int@2))"), Value.VNum(3))
  }

  test("arithmetic keeps the left stage under equivalent constraints") {
    val src = "sfun[a, b: a <= b, b <= a] => fun(x: Int@a) => fun(y: Int@b) => x + y"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "sfun[$s0] => sfun[$s1: $s0 <= $s1, $s1 <= $s0] => fun(x: Int @ $s0): Int @ $s1 ->[(1 | $s0)] Int @ $s0 => fun(y: Int @ $s1): Int @ $s0 => x +@$s0 y")
  }

  test("conditionals preserve equivalent branch stages through identity coercion") {
    {
      val src = "sfun[a, b: a <= b, b <= a] => fun(x: Int@a) => fun(y: Int@b) => if true then x else y"
      assertEquals(pretty.expr(elaborate(parse(src))),
        "sfun[$s0] => sfun[$s1: $s0 <= $s1, $s1 <= $s0] => fun(x: Int @ $s0): Int @ $s1 -> Int @ $s0 => fun(y: Int @ $s1): Int @ $s0 =>" +
        " if true then x else y")
      assertEquals(run(s"($src)[1, 1](2)(3)"), Value.VNum(2))
    }
    {
      val src = "sfun[a, b: a <= b, b <= a] => fun(x: Int@a) => fun(y: Int@b) => if false then y else x"
      assertEquals(pretty.expr(elaborate(parse(src))),
        "sfun[$s0] => sfun[$s1: $s0 <= $s1, $s1 <= $s0] => fun(x: Int @ $s0): Int @ $s1 -> Int @ $s1 => fun(y: Int @ $s1): Int @ $s1 =>" +
        " if false then y else x")
      assertEquals(run(s"run(($src)[2, 2](2)(3))"), Value.VNum(2))
    }
    {
      val src = "sfun[a, b: a <= b, b <= a] => fun(p: Bool@a) => " +
        "fun(x: Int@b) => if p then x else x"
      assertEquals(pretty.expr(elaborate(parse(src))),
        "sfun[$s0] => sfun[$s1: $s0 <= $s1, $s1 <= $s0] => fun(p: Bool @ $s0): Int @ $s1 ->[(1 | $s0)] Int @ $s1 => fun(x: Int @ $s1): " +
        "Int @ $s1 => if@$s0 p then x else x")
    }
  }

  test("constrained promotion from stage 1 to stage 1") {
    val src = "let promote[a, b: a <= b](x: Int@a) = lift[b](x) in promote[1, 1](3)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "let promote[$s0, $s1: $s0 <= $s1] (x: Int @ $s0): Int @ $s1 = lift[$s1](x) in promote[1, 1] 3")
    assertEquals(run(src), Value.VNum(3))
  }

  test("constrained promotion from stage 1 to stage 2") {
    val src = "(let promote[a, b: a <= b] (x: Int @ a) = lift[b](x) in fun(unit: Unit) => promote[1, 2] 3) (())"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "(let promote[$s0, $s1: $s0 <= $s1] (x: Int @ $s0): Int @ $s1 = lift[$s1](x) in fun(unit: Unit): Int @ 2 => promote[1, " +
      "2] 3) (())")
    assertEquals(run(s"run($src)"), Value.VNum(3))
  }

  test("constrained promotion from stage 2 to stage 2") {
    val src = "(let promote[a, b: a <= b] (x: Int @ a) = lift[b](x) in fun(unit: Unit) => promote[2, 2] 3) (())"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "(let promote[$s0, $s1: $s0 <= $s1] (x: Int @ $s0): Int @ $s1 = lift[$s1](x) in fun(unit: Unit): Int @ 2 => promote[2, " +
      "2] (lift[2](3))) (())")
    assertEquals(run(s"run($src)"), Value.VNum(3))
  }

  test("arithmetic checks stage ordering through transitive constraints") {
    val typed = elaborate(parse("sfun[a, b, c: a <= b, b <= c] => fun(x: Int@c) => fun(y: Int@a) => x + y"))
    assertEquals(pretty.expr(typed),
      "sfun[$s0] => sfun[$s1] => sfun[$s2: $s0 <= $s1, $s1 <= $s2] => fun(x: Int @ $s2): Int @ $s0 ->[((1 | (1 | case($s2, 1, case($s0, 2, 1)))) | $s2)] Int @ $s2 => fun(y: Int @ $s0): Int @ $s2 => x +@$s2 lift[$s2](y)")
  }

  test("entailment combines constraints from separate stage bindings") {
    val src = "sfun[a] => sfun[b: a <= b] => sfun[c: b <= c] => fun(x: Int@a) => lift[c](x)"
    assertEquals(pretty.expr(elaborate(parse(src))),
      "sfun[$s0] => sfun[$s1: $s0 <= $s1] => sfun[$s2: $s1 <= $s2] => fun(x: Int @ $s0): Int @ $s2 => lift[$s2](x)")
    assertEquals(run(s"run(($src)[1, 2, 2](3))"), Value.VNum(3))
  }

  test("shadowed stage bindings retain independent constraints") {
    val src = "sfun[s: 2 <= s] => fun(x: Int@s) => sfun[s: s <= 1] => fun(y: Int@s) => x + y"
    assertEquals(pretty.expr(elaborate(parse(src))),
      "sfun[$s0: 2 <= $s0] => fun(x: Int @ $s0): forall[$s1: $s1 <= 1]. Int @ $s1 ->[((1 | (1 | case($s0, 1, case($s1, 2, 1)))) | $s0)] Int @ $s0 => sfun[$s1: $s1 <= 1] => fun(y: Int @ $s1): Int @ $s0 => x +@$s0 lift[$s0](y)")
    assertEquals(run(s"run(($src)[2](3)[1](4))"), Value.VNum(7))
  }

  test("constrained stage application instantiated at [1, 1]") {
    val src = "let id[s](x: Int@s) = x in let use[a, b: a <= b](x: Int@b) = id[b](x) in use[1, 1](3)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "let id[$s0] (x: Int @ $s0): Int @ $s0 = x in let use[$s1, $s2: $s1 <= $s2] (x: Int @ $s2): Int @ $s2 = id[$s2] x in use[1," +
      " 1] 3")
    assertEquals(run(src), Value.VNum(3))
  }

  test("constrained stage application instantiated at [1, 2]") {
    val src = "(let id[s](x: Int@s) = x in let use[a, b: a <= b](x: Int@b) = id[b](x) in fun(unit: Unit) => use[1, 2](3))(())"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "(let id[$s0] (x: Int @ $s0): Int @ $s0 = x in let use[$s1, $s2: $s1 <= $s2] (x: Int @ $s2): Int @ $s2 = id[$s2] x in " +
      "fun(unit: Unit): Int @ 2 => use[1, 2] (lift[2](3))) (())")
    assertEquals(run(s"run($src)"), Value.VNum(3))
  }

  test("constraints compose transitively") {
    val src = "sfun[a, b, c, d: a <= b, b <= c, c <= d] => fun(x: Int@a) => lift[d](x)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "sfun[$s0] => sfun[$s1] => sfun[$s2] => sfun[$s3: $s0 <= $s1, $s1 <= $s2, $s2 <= $s3] => fun(x: Int @ $s0): Int @ $s3 => " +
      "lift[$s3](x)")
  }

  test("references preserve the stages of their element types") {
    {
      val src = "ref@2(lift[2](1))"
      val typed = elaborate(parse(src))
      assertEquals(typed.ty, Some(TRef(TInt.at(Dyn)).at(Dyn)))
      assertEquals(pretty.expr(typed), "ref@2(lift[2](1))")
    }
    {
      val src = "(ref@2(lift[2](1)): Code[Ref[Int]])"
      val typed = elaborate(parse(src))
      assertEquals(typed.ty, Some(TRef(TInt.at(Dyn)).at(Dyn)))
      assertEquals(pretty.expr(typed), "ref@2(lift[2](1))")
      assertEquals(run(s"run(!@2 $src)"), Value.VNum(1))
    }
    {
      val src = "!@2(ref@2(lift[2](1)))"
      val typed = elaborate(parse(src))
      assert(Nil.implyTyEq(typed.ty.get, TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "!@2 ref@2(lift[2](1))")
      assertEquals(run(s"run($src)"), Value.VNum(1))
    }
    {
      val src = "!@1(ref@1(lift[2](1)))"
      val typed = elaborate(parse(src))
      assert(Nil.implyTyEq(typed.ty.get, TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "! ref(lift[2](1))")
      assertEquals(run(s"run($src)"), Value.VNum(1))
    }
    {
      val src = "ref@2(ref@2(lift[2](1)))"
      val typed = elaborate(parse(src))
      assertEquals(typed.ty, Some(TRef(TRef(TInt.at(Dyn)).at(Dyn)).at(Dyn)))
      assertEquals(pretty.expr(typed), "ref@2(ref@2(lift[2](1)))")
    }
    {
      val src = "sfun[s] => fun(r: Ref[Int@s]@s) => !@s r"
      val typed = elaborate(parse(src))
      assertEquals(pretty.expr(typed),
        "sfun[$s0] => fun(r: Ref[Int @ $s0] @ $s0): Int @ $s0 => !@$s0 r")
      assertEquals(run(s"($src)[1](ref@1(1))"), Value.VNum(1))
      assertEquals(run(s"run(($src)[2](ref@2(lift[2](1))))"), Value.VNum(1))
    }
  }

  test("stage-polymorphic references instantiated at stage 1") {
    val src = "let use[s] = let cell = ref@s(lift[s](1)) in let ignored = cell :=@s lift[s](2) in !@s cell in use[1]"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "let use[$s0] = let cell = ref@$s0(lift[$s0](1)) in let ignored = cell :=@$s0 lift[$s0](2) in !@$s0 cell in use[1]")
    assertEquals(run(src), Value.VNum(2))
  }

  test("stage-polymorphic references instantiated at stage 2") {
    val src = "(let use[s] = let cell = ref@s(lift[s](1)) in let ignored = cell :=@s lift[s](2) in !@s cell in fun(unit: Unit) => use[2])(())"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "(let use[$s0] = let cell = ref@$s0(lift[$s0](1)) in let ignored = cell :=@$s0 lift[$s0](2) in !@$s0 cell in " +
      "fun(unit: Unit): Int @ 2 => use[2]) (())")
    assertEquals(run(s"run($src)"), Value.VNum(2))
  }

  test("function subtyping coerces arguments contravariantly and results covariantly") {
    val src = "fun(x: Code[Int]): Int => 7"
    val expected = TFun(TInt, TInt.at(Dyn), Dyn)
    val typed = elaborate(parse(s"(($src): Int ->[2] Code[Int])"))
    assertEquals(pretty.expr(typed),
      "let $s0 (x: Int @ 2): Int = 7 in lift[1](fun($s1: Int): Int @ 2 => lift[2]($s0 (lift[2]($s1))))")
    assert(Nil.implyTyEq(typed.ty.get, expected.at()))
    assertEquals(instar.interp.eval(ERun(EApp(typed, ENum(3), Some(Sta))))._1,
      Value.VNum(7))
    val lifted = elaborate(parse(s"(($src): Code[Int -> Int])"))
    assertEquals(pretty.expr(lifted),
      "let $s0 (x: Int @ 2): Int = 7 in fun@2($s1: Int @ 2): Int @ 2 => lift[2]($s0 $s1)")
    assertEquals(instar.interp.eval(ERun(EApp(lifted, ELift(ENum(3), Dyn), Some(Dyn))))._1,
      Value.VNum(7))
  }

  test("fresh names restart for each program and remain distinct within a program") {
    val src = """
      let f: Int ->[2] Code[Int] = fun(x: Code[Int]): Int => 1 in
      let g: Int ->[2] Code[Int] = fun(y: Code[Int]): Int => 2 in g
    """
    assertEquals(pretty.expr(elaborate(parse(src))),
      "let f = let $s0 (x: Int @ 2): Int = 1 in lift[1](fun($s1: Int): Int @ 2 => lift[2]($s0 (lift[2]($s1)))) in let g = let $s2 (y: Int @ 2): Int = 2 in lift[1](fun($s3: Int): Int @ 2 => lift[2]($s2 (lift[2]($s3)))) in g")
    assertEquals(pretty.expr(elaborate(parse(src))),
      "let f = let $s0 (x: Int @ 2): Int = 1 in lift[1](fun($s1: Int): Int @ 2 => lift[2]($s0 (lift[2]($s1)))" +
      ") in let g = let $s2 (y: Int @ 2): Int = 2 in lift[1](fun($s3: Int): Int @ 2 => lift[2]($s2 " +
      "(lift[2]($s3)))) in g")
  }

  test("function coercions evaluate their source once before calls") {
    val src = """
      let cell = ref(0) in
      let make(u: Unit): Int -> Int =
        let ignored = cell := !cell + 1 in fun(x: Int) => x in
      let f: Int ->[2] Code[Int] = make(()) in
      (fun(first: Code[Int]) => (fun(second: Code[Int]) => lift[2](!cell))(f(2)))(f(1))
    """
    assertEquals(pretty.expr(elaborate(parse(src))),
      "let cell = ref(0) in let make (u: Unit): Int -> Int = let ignored = cell := ! cell + 1 in fun(x: Int): Int => x in let f = let $s0 = make (()) in lift[1](fun($s1: Int): Int @ 2 => lift[2]($s0 $s1)) in (fun(first: Int @ 2): Int @ 2 => (fun(second: Int @ 2): Int @ 2 => lift[2](! cell)) (f 2)) (f 1)")
    assertEquals(run(s"run($src)"), Value.VNum(1))
  }

  test("lifting respects stage ordering and is idempotent") {
    assertEquals(pretty.expr(elaborate(parse("lift[2](lift[2](1))"))),
      "lift[2](1)")
    assertEquals(run("run(lift[2](lift[2](1)))"), Value.VNum(1))
  }

  test("run erases staged types in a closed code-producing expression") {
    val direct = "run(lift[2](fun(x: Code[Int]) => x))(3)"
    assertEquals(pretty.expr(elaborate(parse(direct))),
      "(run(fun@2(x: Int @ 2): Int @ 2 => x)) 3")
    assertEquals(run(direct), Value.VNum(3))
    val staged = "run((sfun[s] => fun@s(x: Code[Int]) => x)[2])(3)"
    val typed = elaborate(parse(staged))
    assertEquals(pretty.expr(typed),
      "(run((sfun[$s0] => fun@$s0(x: Int @ 2): Int @ 2 => x)[2])) 3")
    assert(Nil.implyTyEq(typed.ty.get, TInt.at()))
    assertEquals(run(staged), Value.VNum(3))
    val ascribed = "run((lift[2](1): Int@2))"
    assertEquals(pretty.expr(elaborate(parse(ascribed))),
      "run(lift[2](1))")
    assertEquals(run(ascribed), Value.VNum(1))
  }

  test("rechecking a stage lambda preserves its original binder and body type") {
    val original = elaborate(parse("sfun[s] => fun(x: Int@s) => x")).asInstanceOf[ESLam]
    val checked = new TypeChecker(Mode.Core).infer(Ctx(), original).asInstanceOf[ESLam]
    assertNotEquals(checked.s, original.s)
    assertEquals(original.body.asInstanceOf[ELam].body.ty, Some(TInt.at(SVar(original.s))))
    assertEquals(checked.body.asInstanceOf[ELam].body.ty, Some(TInt.at(SVar(checked.s))))
  }

  test("stage binders shadow without capturing outer stages or constraints") {
    val src = "sfun[s] => sfun[s: 2 <= s] => fun(x: Int@s) => x + 1"
    assertEquals(pretty.expr(elaborate(parse(src))),
      "sfun[$s0] => sfun[$s1: 2 <= $s1] => fun(x: Int @ $s1): Int @ $s1 => x +@$s1 lift[$s1](1)")
    assertEquals(run(s"run(($src)[1, 2](3))"), Value.VNum(4))
    val capture = "sfun[t] => fun(f: forall[s]. forall[t: s <= t]. Int@s -> Int@t) => f[t]"
    val expected = instar.parser.parseType(
      "forall[t]. (forall[s]. forall[u: s <= u]. Int@s -> Int@u) -> " +
      "(forall[u: t <= u]. Int@t -> Int@u)")
    val captured = elaborate(parse(capture))
    assertEquals(pretty.expr(captured),
      "sfun[$s0] => fun(f: forall[s]. forall[t: s <= t]. Int @ s -> Int @ t): forall[t: $s0 <= t]. Int @ $s0 -> " +
      "Int @ t => f[$s0]")
    assert(Nil.implyTyEq(captured.ty.get, expected))

  }

  test("fix checks an annotated ordinary recursive body") {
    val src = "fix f: Int -> Int. fun(n: Int) => if n <= 0 then 1 else f(n - 1)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "letrec f (n: Int): Int = if n <= 0 then 1 else f (n - 1) in f")
    assertEquals(run(s"($src)(3)"), Value.VNum(1))
  }

  test("ordinary recursion can return a staged value") {
    val src = "sfun[s] => fix f: Int ->[s] Int@s. fun(n: Int) => if n <= 0 then lift[s](1) else f(n - 1)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed),
      "sfun[$s0] => letrec f (n: Int): Int @ $s0 = if n <= 0 then lift[$s0](1) else f (n - 1) in f")
    assertEquals(run(s"($src)[1](3)"), Value.VNum(1))
    assertEquals(run(s"run(($src)[2](3))"), Value.VNum(1))
  }

  test("fix supports annotated polymorphic recursion") {
    val src = "fix f: forall[s]. Int ->[s] Int@s. sfun[s] => fun(n: Int) => " +
      "if n <= 0 then lift[s](1) else f[s](n - 1)"
    assertEquals(pretty.expr(elaborate(parse(src))),
      "letrec f[$s0] (n: Int): Int @ $s0 = if n <= 0 then lift[$s0](1) else f[$s0] (n - 1) in f")
    assertEquals(run(s"($src)[1](3)"), Value.VNum(1))
    assertEquals(run(s"run(($src)[2](3))"), Value.VNum(1))
  }

  test("stage-polymorphic recursion can produce a primitive value") {
    val src = "fix f: forall[s] =>[s] Int@s. sfun[s] => lift[s](7)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), "letrec f[$s0] = lift[$s0](7) in f")
    assertEquals(run(s"($src)[1]"), Value.VNum(7))
    assertEquals(run(s"run(($src)[2])"), Value.VNum(7))
  }

  test("stage-polymorphic recursion checks the body effect bound") {
    val src = "fix f: forall[s] =>[2] Int@s. sfun[s] => lift[s](7)"
    val typed = elaborate(parse(src))
    assertEquals(pretty.expr(typed), "letrec f[$s0] = lift[$s0](7) in f")
    val checked = typeCheck(typed)
    assert(Nil.implyTyEq(checked.ty.get, typed.ty.get))
  }

  test("coerce primitives") {
    {
      val expr = parse("fun(x: Int): Int@2 => 1")
      val inferred = elaborate(expr)
      assertEquals(pretty.expr(inferred),
        "fun(x: Int): Int @ 2 => lift[2](1)")
    }
    {
      val expr = parse("fun(x: Int): Unit@2 => ()")
      val inferred = elaborate(expr)
      assertEquals(pretty.expr(inferred),
        "fun(x: Int): Unit @ 2 => lift[2](())")
    }
    {
      val expr = parse("fun(x: Int): Bool@2 => true")
      val inferred = elaborate(expr)
      assertEquals(pretty.expr(inferred),
        "fun(x: Int): Bool @ 2 => lift[2](true)")
    }
  }

  test("coerce var") {
    {
      val expr = parse("fun(x: Int): Int@2 => x")
      val inferred = elaborate(expr)
      assertEquals(pretty.expr(inferred),
        "fun(x: Int): Int @ 2 => lift[2](x)")
    }
    {
      val expr = parse("sfun[s] => fun(x: Int): Int@s => x")
      val inferred = elaborate(expr)
      assertEquals(pretty.expr(inferred),
        "sfun[$s0] => fun(x: Int): Int @ $s0 => lift[$s0](x)")
    }
  }

class ElabNegativeTest extends FunSuite:
  test("floating-point arithmetic requires matching operands and explicit numeric conversion") {
    intercept[TypeException] { elaborate(parse("1.5 + 2")) }
    intercept[TypeException] { elaborate(parse("1 < 2.5")) }
    intercept[TypeException] { elaborate(parse("toFloat(1.5)")) }
    intercept[TypeException] { elaborate(parse("-true")) }
  }

  test("arithmetic cannot promote its inferred left operand") {
    intercept[TypeException] { elaborate(parse("1 + lift[2](2)")) }
    intercept[TypeException] {
      elaborate(parse("sfun[a, b] => fun(x: Int@a) => fun(y: Int@b) => x + y"))
    }
  }

  test("conditionals cannot promote their inferred then branch") {
    intercept[TypeException] { elaborate(parse("if true then 1 else lift[2](2)")) }
    intercept[TypeException] { elaborate(parse("if lift[2](true) then 1 else 2")) }
    intercept[TypeException] { elaborate(parse("sfun[s] => fun(b: Bool@s) => if b then 1 else 2")) }
  }

  test("surface recursion requires an explicit abstraction at stage 1") {
    intercept[TypeException] { elaborate(parse("fix f: Int -> Int. if true then fun(x: Int) => x else f")) }
    intercept[TypeException] { elaborate(parse("fix f: forall[s]. Int. if true then sfun[s] => 1 else f")) }
    intercept[TypeException] { elaborate(parse("fix f: Code[Int -> Int]. fun@2(x: Int@2) => x")) }
  }

  test("arrays require compatible element, size, index, and operation stages") {
    intercept[TypeException] { elaborate(parse("fun(a: Array[Int]@2) => a")) }
    intercept[TypeException] { elaborate(parse("alloc(false, 0)")) }
    intercept[TypeException] { elaborate(parse("alloc@2(2, 0)")) }
    intercept[TypeException] { elaborate(parse("get(alloc(2, 0), true)")) }
    intercept[TypeException] { elaborate(parse("set(alloc(2, 0), 0, false)")) }
    intercept[TypeException] { elaborate(parse("len(1)")) }
    intercept[TypeException] { elaborate(parse("get@2(alloc(2, 0), 0)")) }
    intercept[TypeException] { elaborate(parse("set@2(alloc(2, 0), 0, 1)")) }
    intercept[TypeException] { elaborate(parse("len@2(alloc(2, 0))")) }
  }

  test("core array operations require explicit stages and staged operands") {
    intercept[TypeException] { typeCheck(parse("alloc(2, 0)")) }
    intercept[TypeException] { typeCheck(parse("get(alloc@1(2, 0), 0)")) }
    intercept[TypeException] { typeCheck(parse("set(alloc@1(2, 0), 0, 1)")) }
    intercept[TypeException] { typeCheck(parse("len(alloc@1(2, 0))")) }
    intercept[TypeException] { typeCheck(parse("get@2(alloc@2(lift[2](2), lift[2](0)), 0)")) }
  }

  test("references require well-formed element stages and matching operation stages") {
    intercept[TypeException] { elaborate(parse("fun(r: Ref[Int@1]@2) => r")) }
    intercept[TypeException] { elaborate(parse("sfun[s] => fun(r: Ref[Int]@s) => r")) }
    intercept[TypeException] { elaborate(parse("ref@2(1)")) }
    intercept[TypeException] { elaborate(parse("!@1(ref@2(lift[2](1)))")) }
    intercept[TypeException] { elaborate(parse("!@2(ref@1(lift[2](1)))")) }
    intercept[TypeException] { elaborate(parse("ref@2(lift[2](1)) :=@1 2")) }
    intercept[TypeException] { elaborate(parse("ref@1(lift[2](1)) :=@2 lift[2](2)")) }
  }

  test("function annotations cannot place components before the function") {
    intercept[TypeException] { elaborate(parse("fun(f: (Int@1 -> Int@1)@2) => f")) }
    intercept[TypeException] { elaborate(parse("fun(f: (Int@1 -> Int@2)@2) => f")) }
    intercept[TypeException] { elaborate(parse("fun(f: (Int@2 -> Int@1)@2) => f")) }
  }

  test("well-formedness checks expanded types and nested function annotations") {
    intercept[TypeException] {
      elaborate(parse("fun(f: ((Int@1 -> Int@1)@2 -> Int@2)@2) => f"))
    }
    intercept[TypeException] {
      elaborate(parse("fun(f: Code[forall[s]. Int@s]) => f"))
    }
  }

  test("programs reject dynamic effects with static results") {
    intercept[TypeException] { elaborate(parse("let x = lift[2](1) in 2")) }
  }

  test("conditionals reject unsafe contravariant function conversion") {
    intercept[TypeException] {
      elaborate(parse("if true then fun(x: Code[Int]): Int => 1 else fun(x: Int): Code[Int] => x"))
    }
  }

  test("a dynamic conditional cannot restage static function components") {
    intercept[TypeException] {
      elaborate(parse("if lift[2](true) then fun(x: Int) => x else fun(x: Int) => x"))
    }
  }

  test("infer rejects unannotated recursive letrec") {
    val src =
      "letrec fact = fun(n: Int) => if n <= 1 then 1 else n * fact(n - 1) in fact(5)"
    intercept[TypeException] { elaborate(parse(src)) }
  }

  test("fix requires an explicit recursive type") {
    intercept[TypeException] { elaborate(parse("fix f. fun(x: Int): Int => x")) }
  }

  test("fix rejects primitive and reference recursive types") {
    intercept[TypeException] { elaborate(parse("fix f: Int. 1")) }
    intercept[TypeException] { elaborate(parse("fix f: Ref[Int]. ref(0)")) }
  }

  test("fix checks its body against the declared recursive type") {
    intercept[TypeException] { elaborate(parse("fix f: Int -> Int. fun(x: Int) => false")) }
  }

  test("fix rejects an explicit stage that disagrees with its type") {
    intercept[TypeException] { elaborate(parse("fix@2 f: Int -> Int. fun(x: Int) => x")) }
    intercept[TypeException] { elaborate(parse("fix@1 f: Code[Int -> Int]. fun@2(x: Code[Int]) => x")) }
    intercept[TypeException] {
      elaborate(parse("sfun[s] => fix@1 f: (Int@s -> Int@s)@s. fun@s(x: Int@s) => x"))
    }
    intercept[TypeException] {
      elaborate(parse("fix@2 f: forall[s]. Int@s -> Int@s. sfun[s] => fun(x: Int@s) => x"))
    }
  }

  test("fix rejects ill-scoped recursive types") {
    intercept[TypeException] { elaborate(parse("fix f: Int@missing -> Int. fun(x: Int) => x")) }
  }

  test("checking rejects incompatible result types") {
    intercept[TypeException] { elaborate(parse("(1 < 2 : Code[Int])")) }
  }

  test("conditionals reject incompatible branch types") {
    intercept[TypeException] { elaborate(parse("if true then 1 else false")) }
  }

  test("conditionals reject ascription to an earlier stage") {
    intercept[TypeException] { elaborate(parse("((if lift[2](true) then 1 else 2): Int)")) }
  }

  test("stage applications reject backward promotion") {
    intercept[TypeException] {
      elaborate(parse("let promote[a, b: a <= b](x: Int@a) = lift[b](x) in promote[2, 1](lift[2](3))"))
    }
  }

  test("stage applications reject an unsatisfied constraint") {
    intercept[TypeException] { elaborate(parse("let force[s: 2 <= s] = 1 in force[1]")) }
  }

  test("unsatisfiable constraints reject stage 1") {
    intercept[TypeException] { elaborate(parse("(sfun[s: 2 <= s, s <= 1] => 1)[1]")) }
  }

  test("unsatisfiable constraints reject stage 2") {
    intercept[TypeException] { elaborate(parse("(sfun[s: 2 <= s, s <= 1] => 1)[2]")) }
  }

  test("stage binders reject unbound variables") {
    intercept[TypeException] { elaborate(parse("sfun[s: s <= missing] => 1")) }
    intercept[TypeException] { elaborate(parse("sfun[a] => lift[missing](1)")) }
  }

  test("lifting requires stage ordering to follow from the constraints") {
    intercept[TypeException] { elaborate(parse("sfun[a, b] => fun(x: Int@a) => lift[b](x)")) }
    intercept[TypeException] {
      elaborate(parse("sfun[a, b, c: a <= c] => fun(x: Int@a) => lift[b](x)"))
    }
  }

  test("function subtyping rejects incompatible argument types") {
    intercept[TypeException] {
      elaborate(parse("((fun(x: Int): Int => x): Code[Int] -> Int)"))
    }
  }

  test("lifting rejects backward stages and unannotated functions") {
    intercept[TypeException] { elaborate(parse("lift[1](lift[2](1))")) }
    intercept[TypeException] { elaborate(parse("lift[2](fun(x: Int) => x)")) }
  }

  test("run rejects an open code-producing expression") {
    intercept[TypeException] { elaborate(parse("let x = lift[2](1) in run(x)")) }
  }

  test("shadowed stage binders retain their inner constraints") {
    val src = "sfun[s] => sfun[s: 2 <= s] => fun(x: Int@s) => x + 1"
    intercept[TypeException] { elaborate(parse(s"($src)[2, 1](1)")) }
  }

class CoreTypingTest extends FunSuite:
  test("inference derives the effect even when the input already has one") {
    val typed = typeCheck(ENum(1).withType(TInt, CodeGen))
    assertEquals(typed.effect, Pure)
  }

  test("an ascription checks an open expression in the supplied context") {
    val ctx = Ctx() + "T" + ("x" -> TVar("T"))
    val typed = new TypeChecker(Mode.Core).infer(ctx, parse("(x: T)"))
    assertEquals(typed.ty, Some(TVar("T")))
  }

  test("arithmetic keeps explicit stages and lifts") {
    {
      val typed = typeCheck(parse("1 +@1 2"))
      assertEquals(typed.ty, Some(TInt))
      assertEquals(pretty.expr(typed), "1 + 2")
    }
    {
      val typed = typeCheck(parse("lift[2](1) +@2 lift[2](2)"))
      assertEquals(typed.ty, Some(TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "lift[2](1) +@2 lift[2](2)")
    }
    {
      val typed = typeCheck(parse("sfun[s] => fun(x: Int@s) => x +@s lift[s](1)"))
      assert(Nil.implyTyEq(typed.ty.get,
        TForallSt("s", TFun(TInt.at(Stage.SVar("s")), TInt.at(Stage.SVar("s")), Stage.SVar("s")))))
      assertEquals(pretty.expr(typed), "sfun[$s0] => fun(x: Int @ $s0) => x +@$s0 lift[$s0](1)")
    }
    {
      val typed = typeCheck(parse("let x = lift[2](1) in -@2 x"))
      assertEquals(typed.ty, Some(TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "let x = lift[2](1) in -@2 x")
    }
  }

  test("conditionals preserve their branch type") {
    {
      val typed = typeCheck(parse("if@1 true then lift[2](1) else lift[2](2)"))
      assertEquals(typed.ty, Some(TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "if true then lift[2](1) else lift[2](2)")
    }
    {
      val typed = typeCheck(parse("if@2 lift[2](true) then lift[2](1) else lift[2](2)"))
      assertEquals(typed.ty, Some(TInt.at(Dyn)))
      assertEquals(pretty.expr(typed), "if@2 lift[2](true) then lift[2](1) else lift[2](2)")
    }
  }

  test("application checks its argument without coercing it") {
    val typed = typeCheck(parse("(fun(x: Int@2) => x)(lift[2](1))@1"))
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    assertEquals(pretty.expr(typed), "(fun(x: Int @ 2) => x) (lift[2](1))")
  }

  test("let keeps the body's stage independently of the binding") {
    val typed = typeCheck(parse("let x = 1 in lift[2](x)"))
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    assertEquals(pretty.expr(typed), "let x = 1 in lift[2](x)")
  }

  test("stage application checks constraints and substitutes its result type") {
    val typed = typeCheck(parse("(sfun[s: 2 <= s] => lift[s](1))[2]"))
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    assertEquals(pretty.expr(typed), "(sfun[$s0: 2 <= $s0] => lift[$s0](1))[2]")
  }

  test("shadowed stage binders remain independent") {
    val typed = typeCheck(parse("(sfun[s] => sfun[s: 2 <= s] => lift[s](1))[1, 2]"))
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
  }

  test("ascription checks an annotated core lambda") {
    val typed = typeCheck(parse("(fun(x: Int) => x: Int -> Int)"))
    assertEquals(typed.ty, Some(TFun(TInt, TInt)))
    assertEquals(pretty.expr(typed), "(fun(x: Int) => x : Int -> Int)")
  }

  test("recursive bindings keep their body without adding delay wrappers") {
    val typed = typeCheck(parse(
      "letrec@1 f: Int -> Int = fun(x: Int): Int => f(x)@1 in f(1)@1"))
    assertEquals(typed.ty, Some(TInt))
    assertEquals(pretty.expr(typed),
      "letrec f = (fun(x: Int): Int => f x : Int -> Int) in f 1")
  }

  test("references retain their element stages") {
    val typed = typeCheck(parse("let r = ref@1(lift[2](1)) in let u = r :=@1 lift[2](2) in !@1 r"))
    assertEquals(typed.ty, Some(TInt.at(Dyn)))
    assertEquals(pretty.expr(typed),
      "let r = ref(lift[2](1)) in let u = r := lift[2](2) in ! r")
  }

  test("run checks closed code and erases its result type") {
    val typed = typeCheck(parse("run(lift[2](1) +@2 lift[2](2))"))
    assertEquals(typed.ty, Some(TInt))
    assertEquals(pretty.expr(typed), "run(lift[2](1) +@2 lift[2](2))")
  }

  test("elaborated function coercions pass core typing unchanged") {
    val elaborated = elaborate(parse("(fun(x: Int@2) => x : Int ->[2] Int@2)"))
    assertEquals(pretty.expr(elaborated),
      "let $s0 (x: Int @ 2): Int @ 2 = x in lift[1](fun($s1: Int): Int @ 2 => $s0 (lift[2]($s1)))")
    val typed = typeCheck(elaborated)
    assert(Nil.implyTyEq(typed.ty.get, TFun(TInt, TInt.at(Dyn), Dyn)))
    assertEquals(pretty.expr(typed),
      "let $s0 (x: Int @ 2): Int @ 2 = x in lift[1](fun($s1: Int): Int @ 2 => $s0 (lift[2]($s1)))")
  }

class CoreTypingNegativeTest extends FunSuite:
  test("arithmetic requires an explicit stage and matching operand types") {
    intercept[TypeException] { typeCheck(parse("1 + 2")) }
    intercept[TypeException] { typeCheck(parse("1 +@2 lift[2](2)")) }
    intercept[TypeException] { typeCheck(parse("lift[2](1) +@2 2")) }
    intercept[TypeException] { typeCheck(parse("true +@1 2")) }
    intercept[TypeException] { typeCheck(parse("let x = 1 in -x")) }
    intercept[TypeException] { typeCheck(parse("let x = 1 in -@2 x")) }
  }

  test("conditionals require an explicit stage and matching branches") {
    intercept[TypeException] { typeCheck(parse("if true then 1 else 2")) }
    intercept[TypeException] { typeCheck(parse("if@1 true then 1 else lift[2](2)")) }
    intercept[TypeException] { typeCheck(parse("if@2 lift[2](true) then 1 else 2")) }
    intercept[TypeException] { typeCheck(parse("if@1 true then 1 else false")) }
  }

  test("application requires its stage and exact domain type") {
    intercept[TypeException] { typeCheck(parse("(fun(x: Int) => x)(1)")) }
    intercept[TypeException] { typeCheck(parse("(fun(x: Int) => x)(1)@2")) }
    intercept[TypeException] { typeCheck(parse("(fun(x: Int@2) => x)(1)@1")) }
    intercept[TypeException] {
      typeCheck(parse("(fun(f: Int -> Int@2) => 1)(fun(x: Int@2) => x)@1"))
    }
  }

  test("ascriptions and lambda result annotations cannot insert lifts") {
    intercept[TypeException] { typeCheck(parse("(1: Int@2)")) }
    intercept[TypeException] { typeCheck(parse("fun(x: Int): Int@2 => x")) }
    intercept[TypeException] {
      typeCheck(EAscribe(ELam("x", None, EVar("x"), None), TFun(TInt, TInt.at(Dyn), Dyn)))
    }
  }

  test("ascriptions cannot supply missing lambda parameter types") {
    intercept[TypeException] {
      typeCheck(EAscribe(ELam("x", None, EVar("x"), None), TFun(TInt, TInt)))
    }
  }

  test("stage applications reject unsatisfied constraints") {
    intercept[TypeException] { typeCheck(parse("(sfun[s: 2 <= s] => lift[s](1))[1]")) }
    intercept[TypeException] { typeCheck(parse("sfun[a, b] => fun(x: Int@a) => lift[b](x)")) }
  }

  test("recursive bindings require a stage and a compatible recursive type") {
    intercept[TypeException] { typeCheck(parse("letrec f: Int -> Int = fun(x: Int) => x in f")) }
    intercept[TypeException] { typeCheck(parse("letrec@2 f: Int -> Int = fun(x: Int) => x in f")) }
    intercept[TypeException] { typeCheck(parse("letrec@1 f: Int -> Int = fun(x: Int) => false in f")) }
  }

  test("reference operations require stages and exact element types") {
    intercept[TypeException] { typeCheck(parse("ref(1)")) }
    intercept[TypeException] { typeCheck(parse("let r = ref@1(1) in !r")) }
    intercept[TypeException] { typeCheck(parse("let r = ref@1(1) in r := 2")) }
    intercept[TypeException] { typeCheck(parse("let r = ref@1(lift[2](1)) in r :=@1 2")) }
  }

  test("run rejects code that depends on an outer binding") {
    intercept[TypeException] { typeCheck(parse("let x = lift[2](1) in run(x)")) }
  }

  test("stored type annotations cannot bypass core typing") {
    intercept[TypeException] { typeCheck(EVar("missing").withType(TInt)) }
    intercept[TypeException] {
      typeCheck(ELam("x", None, ENum(1), None).withType(TFun(TInt, TInt.at(Dyn), Dyn)))
    }
  }
