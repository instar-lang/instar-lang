package instar.parser

import munit.FunSuite

import instar.interp.Value.*
import instar.interp.eval
import instar.pretty

class PrettyTest extends FunSuite:
  test("printing displays the expansion of Code") {
    val parsed = parse("fun(f: Code[Int@1 -> Int@2]) => f")
    assertEquals(pretty.expr(parsed), "fun(f: (Int @ 2 -> Int @ 2) @ 2) => f")
    assertEquals(parse(pretty.expr(parsed)), parsed)
  }

  test("printing preserves explicit outer stage annotations") {
    val parsed = parse("fun(f: (Int@2 -> Int@2)@2) => f")
    assertEquals(pretty.expr(parsed), "fun(f: (Int @ 2 -> Int @ 2) @ 2) => f")
    assertEquals(parse(pretty.expr(parsed)), parsed)
  }

  test("parse then pretty-print preserves canonical program text") {
    val src = "let f[s1, s2] = fun@s1(x: Int @ s2) => x in f[1, 1] 2"
    val parsed = parse(src)
    val printed = pretty.expr(parsed)

    assertEquals(printed, src)
    assertEquals(parse(printed), parsed)
  }

  test("pretty prints complex application arguments with parentheses") {
    val src = "f x (y + 1)"
    val parsed = parse(src)

    assertEquals(pretty.expr(parsed), src)
  }

  test("pretty prints VCode as exact canonical syntax") {
    val (value, _) = eval(parse("lift[2](1)"))
    val VCode(code) = value
    val printed = pretty.value(value)

    assertEquals(printed, "1")
    assertEquals(parse(printed), code)
  }

  test("pretty prints type and stage polymorphism syntax") {
    val srcs = List(
      "sfun[s] => lift[s](1)",
      "tfun[T] => fun(x: T) => x",
      "f[Int]",
      "lift[2](1)",
      "fun(x: forall[T]. T) => x",
      "fun(x: forall[s]. Int @ s) => x",
      "fun(x: exists[T]. T) => x",
      "pack [Int, 42]",
      "unpack [T, x] = pack [Int, 41] in x + 1",
      "f[s, T]",
      "toFloat(1)",
    )

    srcs.foreach { src =>
      val parsed = parse(src)
      assertEquals(pretty.expr(parsed), src, src)
      assertEquals(parse(pretty.expr(parsed)), parsed, src)
    }
  }
