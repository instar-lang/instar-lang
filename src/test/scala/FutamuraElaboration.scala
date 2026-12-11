package instar.typing

import instar.interp.{FutamuraBase, Value, eval, Opt}
import instar.parser.parse
import instar.pretty

class FutamuraElaborationTest extends FutamuraBase {
  override protected val lookupDecl: String = """
let lookup[A] =
  fix go: Int -> List[A] -> A.
    fun(i: Int) => fun(xs: List[A]): A =>
      match xs with
      | Cons(x, rest) => if i == 0 then x else go(i - 1)(rest) in
  """

  override protected val evalDecl: String = """
let eval[s] =
  fix go: Expr -> List[Int@s] -> List[(Int@s -> Int@s)@s] ->[s] Int@s.
    fun(e: Expr) => fun(env: List[Int@s]) =>
      fun(table: List[(Int@s -> Int@s)@s]): Int@s =>
        match e with
        | Lit(n) => (n: Int@s)
        | Var(i) => lookup[Int@s](i)(env)
        | Add(a, b) => go(a)(env)(table) + go(b)(env)(table)
        | Sub(a, b) => go(a)(env)(table) - go(b)(env)(table)
        | Mul(a, b) => go(a)(env)(table) * go(b)(env)(table)
        | IfZ(c, y, n) =>
          if go(c)(env)(table) == 0 then go(y)(env)(table) else go(n)(env)(table)
        | Let(rhs, rest) =>
          let value = go(rhs)(env)(table) in
          go(rest)(Cons[Int@s](value, env))(table)
        | Call(fid, arg) =>
          let callee = lookup[(Int@s -> Int@s)@s](fid)(table) in
          callee(go(arg)(env)(table)) in
  """

  override protected val buildFunTableDecl: String = """
let buildFunTable[s] = fun(defs: List[Expr]) =>
  let loop =
    fix go: List[Expr] -> List[(Int@s -> Int@s)@s] ->[s] List[(Int@s -> Int@s)@s].
      fun(remaining: List[Expr]) => fun(previous: List[(Int@s -> Int@s)@s]) =>
        match remaining with
        | Nil => previous
        | Cons(body, rest) =>
          let f = fix@s self: (Int@s -> Int@s)@s.
            fun@s(x: Int@s): Int@s =>
              eval[s](body)(Cons[Int@s](x, Nil[Int@s]))(Cons[(Int@s -> Int@s)@s](self, previous)) in
          go(rest)(Cons[(Int@s -> Int@s)@s](f, previous))
  in loop(defs)(Nil[(Int@s -> Int@s)@s]) in
  """

  override protected val evalProgramDecl: String = """
let evalProgram[s] = fun(program: Program): (Int@s -> Int@s)@s =>
  match program with
  | MkProgram(defs, entry) =>
    lookup[(Int@s -> Int@s)@s](entry)(buildFunTable[s](defs)) in
  """

  private val declarations = futamuraSource(exprDecl, listDecl, programDecl,
    lookupDecl, evalDecl, buildFunTableDecl, evalProgramDecl)("")

  private val expectedFactorial = scala.util.Using.resource(
    scala.io.Source.fromResource("elaboration/futamura-factorial.txt"))(_.getLines().map(_.trim).filter(_.nonEmpty).mkString(" "))
  private val expectedFibonacci = scala.util.Using.resource(
    scala.io.Source.fromResource("elaboration/futamura-fibonacci.txt"))(_.getLines().map(_.trim).filter(_.nonEmpty).mkString(" "))

  test("elaboration interprets factorial at stage 1") {
    val typed = elaborate(parse(declarations + factorialDecl + "evalProgram[1](factorial)(5)"))
    assertEquals(pretty.expr(typed),
      expectedFactorial.stripSuffix("evalProgram[2] factorial") + "evalProgram[1] factorial 5")
    Opt.disableAll
    assertEquals(eval(typed)._1, Value.VNum(120))
  }

  test("elaboration compiles factorial at stage 2") {
    val source = declarations + factorialDecl + "evalProgram[2](factorial)"
    val typed = elaborate(parse(s"run($source)(5)"))
    assertEquals(pretty.expr(typed), s"(run($expectedFactorial)) 5")
    Opt.disableAll
    assertEquals(eval(typed)._1, Value.VNum(120))
  }

  test("elaboration interprets fibonacci at stage 1") {
    val typed = elaborate(parse(declarations + fibonacciDecl + "evalProgram[1](fibonacci)(10)"))
    assertEquals(pretty.expr(typed),
      expectedFibonacci.stripSuffix("evalProgram[2] fibonacci") + "evalProgram[1] fibonacci 10")
    Opt.disableAll
    assertEquals(eval(typed)._1, Value.VNum(55))
  }

  test("elaboration compiles fibonacci at stage 2") {
    val source = declarations + fibonacciDecl + "evalProgram[2](fibonacci)"
    val typed = elaborate(parse(s"run($source)(10)"))
    assertEquals(pretty.expr(typed), s"(run($expectedFibonacci)) 10")
    Opt.disableAll
    assertEquals(eval(typed)._1, Value.VNum(55))
  }
}
