package instar.interp

import instar.parser.parse
import instar.pretty
import instar.syntax.Expr
import Value.*

class AlgebraicOptimizationTest extends munit.FunSuite {
  def generate(src: String): Expr = eval(parse(src)) match
    case (VCode(t), _) => t
    case (v, _) => fail(s"Expected residual code, got $v")

  def check(src: String, expected: String, alternatives: String*): Unit =
    val actual = generate(src)
    val targets = (expected +: alternatives).map(parse)
    assert(targets.contains(actual),
      s"Generated ${pretty.expr(actual)}\nExpected ${targets.map(pretty.expr).mkString(" or ")}")

  test("opt-rewriting-1") {
    check(
      """let x = lift[2](1) +@2 lift[2](2) in
         let y = lift[2](1) +@2 lift[2](2) in
         x *@2 y""",
      "9")
  }

  test("opt-rewriting-2") {
    check(
      """fun@2(z: Int @ 2) =>
           let x = z +@2 lift[2](2) in
           let y = lift[2](1) +@2 lift[2](2) in
           x *@2 y""",
      """let x3(x0: Int) =
           let x1 = x0 +@1 2 in
           let x2 = x1 *@1 3 in
           x2
         in x3""")
  }

  def addOnes(n: Int, term: String): String =
    (1 to n).foldLeft(term)((sum, _) => s"lift[2](1) +@2 ($sum)")

  test("psd-1") {
    check(
      "fun@2(x: Int @ 2) => lift[2](1) +@2 x",
      "let x2(x0: Int) = let x1 = 1 +@1 x0 in x1 in x2")
    check(
      "fun@2(x: Int @ 2) => lift[2](3) +@2 (lift[2](1) +@2 x)",
      "let x2(x0: Int) = let x1 = 4 +@1 x0 in x1 in x2")
  }

  test("psd-2") {
    for n <- 1 to 5 do
      check(
        s"fun@2(x: Int @ 2) => ${addOnes(n, "x")}",
        s"let x2(x0: Int) = let x1 = $n +@1 x0 in x1 in x2")
  }

  test("psd-3") {
    for n <- 1 to 5 do
      check(
        s"fun@2(x: Int @ 2) => fun@2(f: (Int -> Int) @ 2) => ${addOnes(n, "f(x)@2")}",
        s"""let x5(x0: Int) =
             let x4(x1: Int -> Int) =
               let x2 = x1(x0)@1 in
               let x3 = $n +@1 x2 in
               x3
             in x4
           in x5""")
  }

  test("psd-dce-1") {
    check(
      "fun@2(x: Int @ 2) => lift[2](3) +@2 (lift[2](1) +@2 x)",
      "let x2(x0: Int) = let x1 = 4 +@1 x0 in x1 in x2")
  }

  test("psd-dce-2") {
    check(
      """fun@2(x: Int @ 2) => fun@2(f: (Int -> Int) @ 2) =>
           let y = lift[2](1) +@2 x in
           let z = x +@2 lift[2](1) in
           f(y)@2 +@2 f(z)@2""",
      """let x7(x0: Int) =
           let x6(x1: Int -> Int) =
             let x2 = 1 +@1 x0 in
             let x3 = x1(x2)@1 in
             let x4 = x1(x2)@1 in
             let x5 = x3 +@1 x4 in
             x5
           in x6
         in x7""")
  }

  test("psd-dce-3") {
    check(
      """fun@2(x: Int @ 2) =>
           let one = lift[2](1) in
           one +@2 (one +@2 (one +@2 (one +@2 (one +@2 x))))""",
      "let x2(x0: Int) = let x1 = 5 +@1 x0 in x1 in x2")
  }

  test("psd-dce-4") {
    check(
      """fun@2(x: Int @ 2) => fun@2(f: (Int -> Int) @ 2) =>
           let one = lift[2](1) in
           one +@2 (one +@2 (one +@2 (one +@2 (one +@2 f(x)@2))))""",
      """let x5(x0: Int) =
           let x4(x1: Int -> Int) =
             let x2 = x1(x0)@1 in
             let x3 = 5 +@1 x2 in
             x3
           in x4
         in x5""")
  }

  test("psd-dce-5") {
    check(
      """fun@2(x: Int @ 2) => fun@2(y: Int @ 2) =>
           (lift[2](1) +@2 x) +@2 (lift[2](1) +@2 y)""",
      """let x5(x0: Int) =
           let x4(x1: Int) =
             let x2 = 2 +@1 x0 in
             let x3 = x1 +@1 x2 in
             x3
           in x4
         in x5""")
  }

  test("psd-dce-6") {
    check(
      """fun@2(f: (Int -> Int) @ 2) => fun@2(x: Int @ 2) => fun@2(y: Int @ 2) =>
           let one = lift[2](1) in
           (one +@2 f(x)@2) +@2 (one +@2 (one +@2 f(y)@2))""",
      """let x9(x0: Int -> Int) =
           let x8(x1: Int) =
             let x7(x2: Int) =
               let x3 = x0(x1)@1 in
               let x4 = x0(x2)@1 in
               let x5 = 3 +@1 x3 in
               let x6 = x4 +@1 x5 in
               x6
             in x7
           in x8
         in x9""")
  }

  test("psd-dce-7") {
    check(
      """fun@2(x: Int @ 2) =>
           let y = (x +@2 x) +@2 x in
           fun@2(z: Int @ 2) => (y +@2 lift[2](2)) +@2 (y +@2 lift[2](1))""",
      """let x5(x0: Int) =
           let x4(x1: Int) =
             let x2 = 6 *@1 x0 in
             let x3 = 3 +@1 x2 in
             x3
           in x4
         in x5""")
  }

  test("psd-dce-8") {
    check(
      """fun@2(x: Int @ 2) =>
           let y = x +@2 x in
           let f = fun@2(z: Int @ 2) => fun@2(w: Int @ 2) =>
             (y +@2 lift[2](1)) +@2 (y +@2 lift[2](1)) in
           f(y)@2""",
      """let x9(x0: Int) =
           let x6(x1: Int) =
             let x5(x2: Int) =
               let x3 = 4 *@1 x0 in
               let x4 = 2 +@1 x3 in
               x4
             in x5
           in
           let x7 = 2 *@1 x0 in
           let x8 = x6(x7)@1 in
           x8
         in x9""",
      """let x9(x0: Int) =
           let x1 = 2 *@1 x0 in
           let x7(x2: Int) =
             let x6(x3: Int) =
               let x4 = 4 *@1 x0 in
               let x5 = 2 +@1 x4 in
               x5
             in x6
           in
           let x8 = x7(x1)@1 in
           x8
         in x9""")
  }

  test("psd-dce-9") {
    check(
      "fun@2(x: Int @ 2) => (x +@2 lift[2](1)) *@2 (x +@2 lift[2](1))",
      """let x5(x0: Int) =
           let x1 = 2 *@1 x0 in
           let x2 = 1 +@1 x1 in
           let x3 = x0 *@1 x0 in
           let x4 = x2 +@1 x3 in
           x4
         in x5""")
  }
}
