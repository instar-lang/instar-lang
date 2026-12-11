package instar.parser

import munit.FunSuite

import instar.syntax.*
import instar.syntax.given
import Expr.*
import Stage.*
import Type.*

class ParserTest extends FunSuite:
  test("function annotations preserve independent stages") {
    assertEquals(parseType("(Int@1 -> Int@1)@2"),
      TAt(TFun(TAt(TInt, Sta), TAt(TInt, Sta)), Dyn))
    assertEquals(parseType("(Int@2 -> Int@1)@1"),
      TAt(TFun(TAt(TInt, Dyn), TAt(TInt, Sta)), Sta))
  }

  test("explicit stage 1 is represented by TAt") {
    assertEquals(parseType("Int@1"), TAt(TInt, Sta))
    assertEquals(parseType("Int"), TInt)
  }

  test("Code expands every type annotation to stage 2") {
    assertEquals(parseType("Code[Int -> Int]"),
      TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
    assertEquals(parseType("Code[Int@1 -> Int@2]"),
      TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
    assertEquals(parseType("Code[Int@s -> Int@a]"),
      TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
    assertEquals(parseType("Code[Int]"), TInt.at(Dyn))
    assertEquals(parseType("Code[Bool@1]"), TBool.at(Dyn))
    assertEquals(parseType("Code[Unit@s]"), TUnit.at(Dyn))
    assertEquals(parseType("Code[(Int@1 -> Ref[Int@1])@1 -> Int@1]"),
      TFun(TFun(TInt.at(Dyn), TRef(TInt.at(Dyn)).at(Dyn)).at(Dyn), TInt.at(Dyn)).at(Dyn))
    assertEquals(parseType("Code[forall[s: 1 <= s]. Int@s]"),
      TForallSt("s", TInt.at(Dyn), List(StageConstraint(Sta, SVar("s")))).at(Dyn))
  }

  test("Code and explicit recursive stage annotations have the same parsed type") {
    val code = parseType("Code[Int -> Int]")
    val annotated = parseType("(Int@2 -> Int@2)@2")
    assertEquals(code, TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
    assertEquals(annotated, TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
    assertEquals(code, annotated)
    assertEquals(parseType("Code[Int -> Int]@1"),
      TAt(TFun(TInt.at(Dyn), TInt.at(Dyn)), Sta))
    assertEquals(parseType("Code[(Int -> Int)@1]"),
      TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
  }

  test("nested Code expands idempotently") {
    assertEquals(parseType("Code[Code[Int@1 -> Int@1]]"),
      TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
  }

  test("lexes and parses let/fun/application") {
    val input = "let inc = fun(x: Int): Int => x + 1 in inc(41)"
    val parsed = parse(input)

    val expected =
      ELet(
        "inc",
        ELam(
          "x",
          Some(TInt),
          EBinOp("+", EVar("x"), ENum(1), None),
          Some(TInt),
        ),
        EApp(EVar("inc"), ENum(41), None),
      )

    assertEquals(parsed, expected)
  }

  test("parses bare function application left-associatively") {
    val parsed = parse("f x y")
    assertEquals(parsed, EApp(EApp(EVar("f"), EVar("x"), None), EVar("y"), None))
  }

  test("parses bare application with parenthesized complex arguments") {
    assertEquals(parse("f x (y + 1)"), parse("f(x)(y + 1)"))
  }

  test("preserves stage application syntax alongside bare term application") {
    assertEquals(parse("add[1] 2 3"), parse("add[1](2)(3)"))
    assertEquals(parse("(mix 1)[2] x"), parse("mix(1)[2](x)"))
  }

  test("parses stage abstractions and stage application") {
    val input = "sfun[s]: forall[s]. Int @ s -> Int => lift[s](1)"
    val parsed = parse(input)

    val lam = parsed.asInstanceOf[ESLam]
    assertEquals(lam.s, "s")
    assertEquals(lam.body, ELift(ENum(1), SVar("s")))
    assertEquals(lam.ty, Some(TForallSt("s", TFun(TAt(TInt, SVar("s")), TInt)).at()))
  }

  test("parses constraints on stage abstractions and universal types") {
    val constraints = List(StageConstraint(SVar("a"), SVar("b")), StageConstraint(SVar("b"), Dyn))
    val src = "sfun[a, b: a <= b, b <= 2] => fun(x: Int@a) => lift[b](x)"
    val parsed = parse(src).asInstanceOf[ESLam].body.asInstanceOf[ESLam]
    assertEquals(parsed.s, "b")
    assertEquals(parsed.constraints, constraints)
    val ty = parseType("forall[a, b: a <= b, b <= 2]. Int@a -> Int@b")
    assertEquals(ty, TForallSt("a", TForallSt("b",
      TFun(TAt(TInt, SVar("a")), TAt(TInt, SVar("b"))), constraints)).at())
  }

  test("constrained function headers preserve constraints in their annotations") {
    val header = "let f[a, b: a <= b](x: Int@a): Int@b = lift[b](x) in f[1, 2](3)"
    val expanded = """
      let f =
        sfun[a] => sfun[b: a <= b] => fun(x: Int@a): Int@b => lift[b](x)
      in f[1, 2](3)
    """
    assertEquals(parse(header), parse(expanded))
  }

  test("rejects malformed constraints and unsupported concrete stages") {
    for src <- List("sfun[s: s < 2] => 1", "sfun[s: s <=] => 1", "lift[0](1)", "lift[3](1)") do
      intercept[ParserException] { parse(src) }
  }

  test("parses joins in latent effects") {
    assertEquals(parseType("Int ->[a | b] Int"), TFun(TInt, TInt, SVar("a") | SVar("b")))
    assertEquals(parseType("forall[s] =>[s | 2] Int@s"),
      TForallSt("s", TAt(TInt, SVar("s")), Nil, SVar("s") | Dyn))
  }

  test("folds concrete joins and cases in latent effects") {
    assertEquals(parseType("Int ->[1 | 2] Int"), TFun(TInt, TInt, Dyn))
    assertEquals(parseType("Int ->[case(1, a, b)] Int"), TFun(TInt, TInt, SVar("a")))
    assertEquals(parseType("Int ->[case(2, a, b)] Int"), TFun(TInt, TInt, SVar("b")))
  }

  test("rejects effect casts and compound stage positions") {
    intercept[ParserException] { parse("1 |> 2") }
    intercept[ParserException] { parse("lift[1 | 2](1)") }
    intercept[ParserException] { parse("lift[case(1, 2, 1)](1)") }
    intercept[ParserException] { parseType("Int@(a | b)") }
    intercept[ParserException] { parseType("Int@case(s, 1, 2)") }
    intercept[ParserException] { parse("f[a | b]") }
    intercept[ParserException] { parse("sfun[s: s | 1 <= 2] => 0") }
    intercept[ParserException] { parseType("Int ->[case(s | 1, 1, 2)] Int") }
  }

  test("parses latent effects in complete types") {
    assertEquals(parseType("Int ->[2] Int@2"), TFun(TInt, TInt.at(Dyn), Dyn))
    assertEquals(parseType("forall[s] =>[s] Int@s"), TForallSt("s", TInt.at(SVar("s")), Nil, SVar("s")))
    assertEquals(parseType("Int ->[case(s, 1, 2)] Int"), TFun(TInt, TInt, SCase(SVar("s"), Sta, Dyn)))
    assertEquals(parseType("Code[Int ->[2] Int]"), TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn))
  }

  test("grouped forall binders attach the effect to the innermost abstraction") {
    assertEquals(parseType("forall[a, b] =>[b] Int@b"),
      TForallSt("a", TForallSt("b", TInt.at(SVar("b")), Nil, SVar("b"))))
  }

  test("pretty printing round-trips compound effects") {
    val ty = parseType("forall[s] =>[case(s, 1, 2)] Int@s ->[s | 2] Int@2")
    val source = EAscribe(ENum(1), ty)
    assertEquals(parse(instar.pretty.expr(source)), source)
  }

  test("rejects unsupported stage join syntax") {
    intercept[ParserException] { parse("lift[2](1) +@1 | 2 lift[2](2)") }
    intercept[ParserException] { parse("x +@a | b y") }
    intercept[Lexer.LexerException] { parse("lift[a ⊔ b](1)") }
    intercept[ParserException] { parse("fun@a | b(x: Int) => x") }
    intercept[ParserException] { parse("f(x)@a | b") }
    intercept[ParserException] { parseType("Int@a | b") }
    intercept[ParserException] { parseType("Int@1 | 2") }
  }

  test("accepts parenthesized atomic stages after @") {
    assertEquals(parse("lift[2](1) +@(2) lift[2](2)"),
      EBinOp("+", ELift(ENum(1), Dyn), ELift(ENum(2), Dyn), Some(Dyn)))
    assertEquals(parse("f(x)@(a)"), EApp(EVar("f"), EVar("x"), Some(SVar("a"))))
  }

  test("parses let annotation as rhs ascription") {
    val input = "let x: Int = 1 in (x : Int)"
    val parsed = parse(input)

    val expected =
      ELet(
        "x",
        EAscribe(ENum(1), TInt),
        EAscribe(EVar("x"), TInt),
      )

    assertEquals(parsed, expected)
  }

  test("desugars let function bindings to the same AST as sfun/fun") {
    val oldSyntax =
      """let add = sfun[s] => fun(x: Int @ s) => fun(y: Int @ s) => x +@s y
        |in add[1](2)(3)
        |""".stripMargin

    val newSyntax =
      """let add[s] (x: Int @ s) (y: Int @ s) = x +@s y
        |in add[1] 2 3
        |""".stripMargin

    assertEquals(parse(newSyntax), parse(oldSyntax))
  }

  test("ordinary function headers annotate the result without fixing a latent effect") {
    assertEquals(parse("let f(x: Int): Int@2 = x in f(1)"),
      parse("let f = fun(x: Int): Int@2 => x in f(1)"))
  }

  test("parses refs with explicit stages") {
    val input = "let cell = ref@1(0) in cell :=@s !@1 cell"
    val parsed = parse(input)

    val expected =
      ELet(
        "cell",
        EAlloc(ENum(0), SNum(1)),
        EAssign(EVar("cell"), EDeref(EVar("cell"), SNum(1)), SVar("s")),
      )

    assertEquals(parsed, expected)
  }

  test("parses unary minus with an explicit stage") {
    val parsed = parse("-@s x")

    assertEquals(parsed, EUnaryOp("-", EVar("x"), SVar("s")))
  }

  test("parses letrec with explicit function type") {
    val input = "letrec id: Int -> Int = fun(x: Int): Int => x in id(3)"
    val parsed = parse(input)

    val expected =
      ELetRec(
        "id",
        EAscribe(
          ELam("x", Some(TInt), EVar("x"), Some(TInt)),
          TFun(TInt, TInt)),
        EApp(EVar("id"), ENum(3), None),
      )

    assertEquals(parsed, expected)
  }

  test("parses letrec without explicit type when rhs exposes one") {
    val input = "letrec id = fun(x: Int): Int => x in id(3)"
    val parsed = parse(input)

    val expected =
      ELetRec(
        "id",
        ELam("x", Some(TInt), EVar("x"), Some(TInt)),
        EApp(EVar("id"), ENum(3), None),
      )

    assertEquals(parsed, expected)
  }

  test("parses stage-polymorphic letrec without explicit type when rhs exposes one") {
    val input = "letrec id = sfun[s] => fun(x: Int @ s): Int @ s => x in id[1](3)"
    val parsed = parse(input)

    val expected =
      ELetRec(
        "id",
        ESLam("s", ELam("x", Some(TAt(TInt, SVar("s"))), EVar("x"), Some(TAt(TInt, SVar("s"))))),
        EApp(ESApp(EVar("id"), SNum(1)), ENum(3), None),
      )

    assertEquals(parsed, expected)
  }

  test("parses letrec without explicit type even when rhs omits return type") {
    val parsed = parse("letrec id = fun(x: Int) => x in id(3)")

    val expected =
      ELetRec(
        "id",
        ELam("x", Some(TInt), EVar("x"), None),
        EApp(EVar("id"), ENum(3), None),
      )

    assertEquals(parsed, expected)
  }

  test("desugars letrec function bindings to the same AST as sfun/fun") {
    val oldSyntax =
      """letrec impPower: forall[s]. Int @ s -> Int -> Ref[Int @ s] @ s -> Int @ s =
        |  sfun[s] => fun(b: Int @ s) => fun(n: Int) => fun(result: Ref[Int @ s] @ s): Int @ s => result
        |in impPower[1](2)(3)(ref(1))
        |""".stripMargin

    val newSyntax =
      """letrec impPower[s] (b: Int @ s) (n: Int) (result: Ref[Int @ s] @ s): Int @ s =
        |  result
        |in impPower[1] 2 3 (ref(1))
        |""".stripMargin

    assertEquals(parse(newSyntax), parse(oldSyntax))
  }

  test("desugars comma-separated letrec stage binders to repeated stage abstractions") {
    val oldSyntax =
      """letrec f[s1][s2] (x: Int @ s2): Int @ s2 =
        |  x
        |in f[1][1](2)
        |""".stripMargin

    val newSyntax =
      """letrec f[s1, s2] (x: Int @ s2): Int @ s2 =
        |  x
        |in f[1][1](2)
        |""".stripMargin

    assertEquals(parse(newSyntax), parse(oldSyntax))
  }

  test("desugars comma-separated let stage binders to repeated stage abstractions") {
    val oldSyntax =
      """let f[s1][s2][s3][s4] = fun@s1(x: Int @ s2) => x
        |in f[1][1][2][2](2)
        |""".stripMargin

    val newSyntax =
      """let f[s1, s2, s3, s4] = fun@s1(x: Int @ s2) => x
        |in f[1][1][2][2](2)
        |""".stripMargin

    assertEquals(parse(newSyntax), parse(oldSyntax))
  }

  test("desugars comma-separated stage application to repeated stage applications") {
    val oldSyntax =
      """let f = sfun[s1] => sfun[s2] => sfun[s3] => fun@s1(x: Int @ s2) => x
        |in f[1][1][2](2)
        |""".stripMargin

    val newSyntax =
      """let f[s1, s2, s3] = fun@s1(x: Int @ s2) => x
        |in f[1, 1, 2](2)
        |""".stripMargin

    assertEquals(parse(newSyntax), parse(oldSyntax))
  }

  test("parses alternating stage and term binders in letrec bindings") {
    val oldSyntax =
      """letrec mix: Int -> (forall[s]. Int @ s -> Int @ s) =
        |  fun(x: Int) => sfun[s] => fun(y: Int @ s): Int @ s => y
        |in mix(1)[2](lift[2](3))
        |""".stripMargin

    val newSyntax =
      """letrec mix (x: Int) [s] (y: Int @ s): Int @ s =
        |  y
        |in (mix 1)[2] lift[2](3)
        |""".stripMargin

    assertEquals(parse(newSyntax), parse(oldSyntax))
  }

  test("desugars fix without an explicit stage to letrec") {
    val parsed = parse("fix loop. fun(x: Int): Int => x")

    val expected =
      ELetRec("loop", ELam("x", Some(TInt), EVar("x"), Some(TInt)), EVar("loop"))

    assertEquals(parsed, expected)
  }

  test("parses fix with @stage syntax") {
    val parsed = parse("fix@2 loop. fun(x: Int): Int => x")

    val expected =
      ELetRec("loop", ELam("x", Some(TInt), EVar("x"), Some(TInt)), EVar("loop"), Some(Dyn))

    assertEquals(parsed, expected)
  }

  test("parses an explicitly annotated recursive binder") {
    assertEquals(parse("fix loop: Int -> Int. fun(x: Int) => x"),
      ELetRec("loop", EAscribe(ELam("x", Some(TInt), EVar("x"), None), TFun(TInt, TInt)), EVar("loop")))
    assertEquals(parse("fix loop: Int -> Int. fun(x: Int) => x"),
      parse("letrec loop: Int -> Int = fun(x: Int) => x in loop"))
  }

  test("parses a staged recursive binder annotation") {
    assertEquals(parse("fix@2 loop: Code[Int -> Int]. fun@2(x: Code[Int]) => x"),
      ELetRec("loop", EAscribe(ELift(ELam("x", Some(TInt.at(Dyn)), EVar("x"), None), Dyn),
        TFun(TInt.at(Dyn), TInt.at(Dyn)).at(Dyn)), EVar("loop"), Some(Dyn)))
    assertEquals(parse("fix@2 loop: Code[Int -> Int]. fun@2(x: Code[Int]) => x"),
      parse("letrec@2 loop: Code[Int -> Int] = fun@2(x: Code[Int]) => x in loop"))
  }

  test("parses standalone types with constructors, staging, and arrows") {
    val ty = parseType("forall[s]. Ref[Int @ s] @ s -> Code[Int]")
    assertEquals(ty, TForallSt("s", TFun(TAt(TRef(TInt.at(SVar("s"))), SVar("s")), TInt.at(Dyn))).at())
  }

  test("skips line comments in programs") {
    val parsed = parse(
      """let x = 1 // keep this ignored
        |in x + 2
        |""".stripMargin)

    val expected =
      ELet(
        "x",
        ENum(1),
        EBinOp("+", EVar("x"), ENum(2), None),
      )

    assertEquals(parsed, expected)
  }

  test("skips block comments in programs") {
    val parsed = parse(
      """let /* binding */ x = ref(0) in /* read it */ !x
        |""".stripMargin)

    val expected =
      ELet(
        "x",
        EAlloc(ENum(0), None),
        EDeref(EVar("x"), None),
      )

    assertEquals(parsed, expected)
  }

  test("parses `tfun[T]` headers and explicit type abstractions") {
    assertEquals(
      parse("let id[T] (x: T) = x in id"),
      ELet(
        "id",
        ETLam("T", ELam("x", Some(TVar("T")), EVar("x"), None)),
        EVar("id"),
      ),
    )
    assertEquals(parse("tfun[T] => 1"), ETLam("T", ENum(1)))
    assertEquals(parse("tfun[T, U] => 1"), ETLam("T", ETLam("U", ENum(1))))
  }

  test("parses type application left-associatively, and applied to terms") {
    assertEquals(parse("f[Int][Bool]"), ETApp(ETApp(EVar("f"), TInt), TBool))
    assertEquals(
      parse("id[Int](5)"),
      EApp(ETApp(EVar("id"), TInt), ENum(5), None),
    )
    assertEquals(
      parse("id[Code[Int]](5)"),
      EApp(ETApp(EVar("id"), TInt.at(Dyn)), ENum(5), None),
    )
  }

  test("parses interleaved type and stage applications") {
    assertEquals(
      parse("h[Int][2](x)"),
      EApp(ESApp(ETApp(EVar("h"), TInt), SNum(2)), EVar("x"), None),
    )
    assertEquals(
      parse("h[2][Int](x)"),
      EApp(ETApp(ESApp(EVar("h"), SNum(2)), TInt), EVar("x"), None),
    )
  }

  test("parses the array primitives") {
    assertEquals(parse("alloc(3, 0)"), EArrAlloc(ENum(3), ENum(0), None))
    assertEquals(parse("get(a, i)"), EArrGet(EVar("a"), EVar("i"), None))
    assertEquals(parse("set(a, i, 1)"), EArrSet(EVar("a"), EVar("i"), ENum(1), None))
    assertEquals(parse("len(a)"), EArrLen(EVar("a"), None))
    assertEquals(parse("get@2(a, i)"), EArrGet(EVar("a"), EVar("i"), Some(SNum(2))))
  }

  test("parses float literals") {
    assertEquals(parse("1.5"), EFloat(1.5))
    assertEquals(parse("0.25"), EFloat(0.25))
    assertEquals(parse("-2.5"), EFloat(-2.5))
    assertEquals(parse("1.5 + 0.5"), EBinOp("+", EFloat(1.5), EFloat(0.5), None))
    assertEquals(parse("1.5 +@2 0.5"), EBinOp("+", EFloat(1.5), EFloat(0.5), Some(SNum(2))))
    // `Double.toString` writes small values as `1.0E-16`, so exponents parse too.
    assertEquals(parse("1.5E-16"), EFloat(1.5e-16))
    assertEquals(parse("2e3"), EFloat(2000.0))
    assertEquals(parse("toFloat(1)"), EUnaryOp("toFloat", ENum(1), None))
    assertEquals(parseType("Float"), TFloat)
  }

  test("`[...]` carries both type and stage arguments, told apart by case") {
    assertEquals(parseType("Code[Int]"), TInt.at(Dyn))
    assertEquals(parseType("Ref[Int]"), TRef(TInt))
    assertEquals(parseType("Array[Int]"), TArr(TInt))
    assertEquals(parseType("Array[Array[Int]]"), TArr(TArr(TInt)))
    assertEquals(parseType("Code[Code[Int]]"), TInt.at(Dyn))

    assertEquals(parse("f[2]"), ESApp(EVar("f"), SNum(2)))
    assertEquals(parse("f[s]"), ESApp(EVar("f"), SVar("s")))
    assertEquals(parse("f[T]"), ETApp(EVar("f"), TVar("T")))
    assertEquals(parse("lift[2](1)"), ELift(ENum(1), SNum(2)))
  }

  test("`forall[T].` is a type forall, `forall[s].` a stage forall") {
    assertEquals(
      parseType("forall[T]. T -> T"),
      TForallTy("T", TFun(TVar("T"), TVar("T"))),
    )
    assertEquals(
      parseType("forall[s]. Int -> Int"),
      TForallSt("s", TFun(TInt, TInt)),
    )
    assertEquals(
      parseType("forall[T]. forall[U]. T -> U"),
      TForallTy("T", TForallTy("U", TFun(TVar("T"), TVar("U")))),
    )
  }

  test("`forall[s, T].` mixes stage and type binders in written order") {
    assertEquals(
      parseType("forall[s, T]. T @ s"),
      TForallSt("s", TForallTy("T", TAt(TVar("T"), SVar("s")))),
    )
  }

  test("`forall[s, u].` binds several stage variables") {
    assertEquals(
      parseType("forall[s, u]. Int@s"),
      TForallSt("s", TForallSt("u", TAt(TInt, SVar("s")))),
    )
    assertEquals(
      parseType("forall[s]. forall[u]. Int@s"),
      TForallSt("s", TForallSt("u", TAt(TInt, SVar("s")))),
    )
  }

  test("`exists[T].` is an existential type, nested like forall") {
    assertEquals(
      parseType("exists[T]. T -> T"),
      TExistsTy("T", TFun(TVar("T"), TVar("T"))),
    )
    assertEquals(
      parseType("exists[T]. exists[U]. T -> U"),
      TExistsTy("T", TExistsTy("U", TFun(TVar("T"), TVar("U")))),
    )
    assertEquals(
      parseType("exists[T, U]. T -> U"),
      TExistsTy("T", TExistsTy("U", TFun(TVar("T"), TVar("U")))),
    )
  }

  test("parses `pack` and `unpack`, symmetric to `tfun` and type application") {
    assertEquals(parse("pack [Int, 42]"), EPack(TInt, ENum(42)))
    assertEquals(
      parse("pack [Code[Int], lift[2](1)]"),
      EPack(TInt.at(Dyn), ELift(ENum(1), SNum(2))),
    )
    assertEquals(
      parse("unpack [T, x] = pack [Int, 41] in x + 1"),
      EUnpack(
        "T",
        "x",
        EPack(TInt, ENum(41)),
        EBinOp("+", EVar("x"), ENum(1), None),
      ),
    )
  }

  test("no type scope: an unknown uppercase name is a type variable wherever it appears") {
    // No scope is tracked: `T` is a `TVar` here even though nothing binds it.
    assertEquals(
      parse("let id[T] (x: T) = x in (1: T)"),
      ELet(
        "id",
        ETLam("T", ELam("x", Some(TVar("T")), EVar("x"), None)),
        EAscribe(ENum(1), TVar("T")),
      ),
    )
    assertEquals(parse("fun(x: T) => x"), ELam("x", Some(TVar("T")), EVar("x"), None))
  }

  test("mixed `[s, T]` applies stage and type in written order") {
    assertEquals(parse("f[s, T]"), ETApp(ESApp(EVar("f"), SVar("s")), TVar("T")))
    assertEquals(parse("f[T, 2]"), ESApp(ETApp(EVar("f"), TVar("T")), SNum(2)))
  }

  test("innermost type binder shadows the outer one") {
    assertEquals(
      parse("tfun[T] => tfun[T] => fun(x: T) => x"),
      ETLam(
        "T",
        ETLam("T", ELam("x", Some(TVar("T")), EVar("x"), None)),
      ),
    )
  }

  test("parses ADTs with constructor applications and match") {
    val parsed = parse(
      """type List[A] = Nil | Cons(A, List[A]) in
        match Cons[Int](1, Nil[Int]) with
        | Nil => 0
        | Cons(x, xs) => x"""
    )
    assertEquals(
      parsed,
      ETypeDecl(
        "List",
        List("A"),
        List(
          Constructor("Nil", Nil),
          Constructor("Cons", List(TVar("A"), TCon("List", List(TVar("A"))))),
        ),
        EMatch(
          ECon("Cons", List(TInt), List(ENum(1), ECon("Nil", List(TInt), Nil))),
          List(MatchCase("Nil", Nil, ENum(0)), MatchCase("Cons", List("x", "xs"), EVar("x"))),
        ),
      ),
    )
  }

  test("preserves the written order of ADT type and stage parameters") {
    assertEquals(
      parse("type T[A, s] = C in C[Int, 2]"),
      ETypeDecl("T", List("A", "s"), List(Constructor("C", Nil)), ECon("C", List(TInt, Dyn), Nil)),
    )
    assertEquals(
      parse("type T[s, A] = C in C[2, Int]"),
      ETypeDecl("T", List("s", "A"), List(Constructor("C", Nil)), ECon("C", List(Dyn, TInt), Nil)),
    )
  }

  test("parses ADTs with both type and stage parameters") {
    val parsed = parse(
      """type List[A, s] = Nil | Cons(A@s, List[A, s]) in
        match Cons[Int, 1](1, Nil[Int, 1]) with
        | Nil => 0
        | Cons(x, xs) => x"""
    )
    assertEquals(
      parsed,
      ETypeDecl(
        "List",
        List("A", "s"),
        List(
          Constructor("Nil", Nil),
          Constructor("Cons", List(TAt(TVar("A"), SVar("s")), TCon("List", List(TVar("A"), SVar("s"))))),
        ),
        EMatch(
          ECon("Cons", List(TInt, Sta), List(ENum(1), ECon("Nil", List(TInt, Sta), Nil))),
          List(MatchCase("Nil", Nil, ENum(0)), MatchCase("Cons", List("x", "xs"), EVar("x"))),
        ),
      ),
    )
  }

  test("parenthesized atomic stages coexist with type arguments") {
    assertEquals(parse("f[(s), Int]"), ETApp(ESApp(EVar("f"), SVar("s")), TInt))
    assertEquals(parse("f[((s)), (Int -> Int)]"),
      ETApp(ESApp(EVar("f"), SVar("s")), TFun(TInt, TInt)))
  }

  test("latent effect joins stop before the next match case") {
    assertEquals(parse("match MkSome(1) with | MkSome(x) => (x: Int ->[s | 1] Int) | MkNone => 0"),
      EMatch(ECon("MkSome", Nil, List(ENum(1))), List(
        MatchCase("MkSome", List("x"), EAscribe(EVar("x"), TFun(TInt, TInt, SVar("s") | Sta))),
        MatchCase("MkNone", Nil, ENum(0)),
      )))
  }
