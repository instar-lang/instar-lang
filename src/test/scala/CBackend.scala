package instar.codegen

import java.nio.charset.StandardCharsets
import java.nio.file.Files
import java.nio.file.Path

import munit.FunSuite
import scala.jdk.CollectionConverters.*
import scala.sys.process.Process
import scala.sys.process.ProcessLogger

import instar.interp.eval
import instar.interp.Value.*
import instar.parser.parse
import instar.syntax.*
import instar.syntax.given
import instar.typing.elaborate
import Expr.*

class CBackendTest extends FunSuite:
  private def evalWithCBackend(src: String): String =
    val result = eval(parse(src))
    CBackend.compileResult(result)

  private def runCompiledC(cSource: String): String =
    val dir = Files.createTempDirectory("instar-c-")
    val cFile = dir.resolve("program.c")
    val exeFile = dir.resolve("program")

    try
      Files.writeString(cFile, cSource, StandardCharsets.UTF_8)

      val compileLog = new StringBuilder
      val compileCode =
        Process(Seq("cc", "-std=c11", cFile.toString, "-o", exeFile.toString))
          .!(ProcessLogger(line => compileLog.append(line).append('\n')))
      assertEquals(compileCode, 0, clues(compileLog.result()))

      Process(Seq(exeFile.toString)).!!.trim
    finally
      deleteRecursively(dir)

  private def parseEvalCompile(src: String): String =
    runCompiledC(evalWithCBackend(src))

  private def deleteRecursively(path: Path): Unit =
    if Files.exists(path) then
      Files.walk(path).iterator().asScala.toList.reverse.foreach(Files.deleteIfExists)

  test("type ascriptions are erased during C generation") {
    val code = VCode(EAscribe(EBinOp1("+", ENum(40), ENum(2)), Type.TInt))
    assertEquals(runCompiledC(CBackend.compile(code)), "42")
  }

  test("compiled simple staged code returns the right value") {
    val out = parseEvalCompile("lift[2](1) +@2 lift[2](2)")
    assertEquals(out, "3")
  }

  test("compiled closure-converted code preserves captured variables") {
    val src = """
      let mkAdd = lift[2](fun(x: Int @ 2) => lift[2](fun(y: Int @ 2) => x +@2 y)) in
      let add40 = mkAdd(lift[2](40))@2 in
      add40(lift[2](2))@2
    """
    val out = parseEvalCompile(src)
    assertEquals(out, "42")
  }

  test("next-stage function with fun2 syntax") {
    val src = """
      let mkAdd = fun@2(x: Int @ 2) => fun@2(y: Int @ 2) => x +@2 y in
      let add40 = mkAdd(lift[2](40))@2 in
      add40(lift[2](2))@2
    """
    val out = parseEvalCompile(src)
    assertEquals(out, "42")
  }

  test("compiled recursive closures preserve recursion") {
    {
      val src = """
        let fib = fix@2 fib. lift[2](fun(n: Code[Int]): Code[Int] =>
          if@2 n <=@2 lift[2](1) then lift[2](1) else n *@2 fib(n -@2 lift[2](1))@2)
        in fib(lift[2](5))@2
      """
      val out = parseEvalCompile(src)
      assertEquals(out, "120")
    }
    {
      val code = VCode(ELetRec("f", ELam("f", None, EVar("f"), None),
        EApp(EVar("f"), ENum(42), Some(Sta)), Some(Sta)))
      assertEquals(runCompiledC(CBackend.compile(code)), "42")
    }
  }

  test("explicit core fix compiles an annotated recursive lambda") {
    val src = """
      let make = fun@2(n: Code[Int]) => n +@2 lift[2](1) in
      let f = fix@2 f: Code[Int -> Int]. fun@2(n: Code[Int]) => make(n)@2 in f(lift[2](41))@2
    """
    assertEquals(runCompiledC(CBackend.compileResult(eval(elaborate(parse(src))))), "42")
  }

  test("compiled core fix supports a symbolic outer stage") {
    val src = """
      let fact = (sfun[s] => fix@s f: (Int@s -> Int@s)@s.
        fun@s(n: Int@s) => if@s n <=@s lift[s](1) then lift[s](1)
          else n *@s f(n -@s lift[s](1))@s)[2]
      in fact(lift[2](5))@2
    """
    assertEquals(runCompiledC(CBackend.compileResult(eval(elaborate(parse(src))))), "120")
  }

  test("compiled reference code returns the right value") {
    val value =
      VCode(
        ELet("r", EAlloc(ENum(1), Sta),
          ELet("_", EAssign(EVar("r"), ENum(2), Sta),
            EDeref(EVar("r"), Sta))))
    val out = runCompiledC(CBackend.compile(value))
    assertEquals(out, "2")
  }

  test("stage-poly imperative power") {
    val src = """
    letrec impPower: forall[s]. Int @ s -> Int -> Ref[Int@s]@s -> Int@s =
      sfun[s] => fun(b: Int@s) => fun(n: Int) => fun(result: Ref[Int@s]@s): Int@s =>
        if n == 0
        then !@s result
        else
          let _ = result :=@s b *@s !@s result in
          impPower[s](b)(n - 1)(result)
    in
    let pow3 = lift[2](fun(x: Code[Int]): Code[Int] => impPower[2](x)(3)(ref@2(lift[2](1)))) in
    pow3(lift[2](4))@2
    """
    val out = parseEvalCompile(src)
    assertEquals(out, "64")
  }

  test("stage-poly imperative power with letrec-header sugar") {
    val src = """
    letrec impPower[s] (b: Int@s) (n: Int) (result: Ref[Int@s]@s): Int@s =
      if n == 0
      then !@s result
      else
        let _ = result :=@s b *@s !@s result in
        impPower[s](b)(n - 1)(result)
    in
    let pow3 = fun@2(x: Code[Int]): Code[Int] => impPower[2](x)(3)(ref@2(lift[2](1))) in
    pow3(lift[2](4))@2
    """
    val out = parseEvalCompile(src)
    assertEquals(out, "64")
  }

  test("let-binding-sugar") {
    val src = """
    |let add[s] (x: Int@s) (y: Int@s) = x +@s y in
    |add[2](lift[2](2))(lift[2](3))
    """.stripMargin
    val out = parseEvalCompile(src)
    assertEquals(out, "5")
  }
