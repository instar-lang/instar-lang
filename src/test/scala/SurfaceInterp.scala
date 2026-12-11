package instar.interp

import instar.parser.parse
import instar.syntax.*
import instar.syntax.given
import Expr.*
import Stage.*
import Value.*

trait SurfaceBase extends munit.FunSuite {
  // normalizeExpr/normalizeValue removes type annotations and ascriptions
  private def normalizeExpr(e: Expr): Expr =
    e match
      case EUnit => EUnit
      case ENum(i) => ENum(i)
      case EBool(b) => EBool(b)
      case EVar(name) => EVar(name)
      case ESLam(s, body, constraints) => ESLam(s, normalizeExpr(body), constraints)
      case ESApp(expr, st) => ESApp(normalizeExpr(expr), st)
      case ELam(x, _, body, _) => ELam(x, None, normalizeExpr(body), None)
      case EBNLam(x, _, body, _) => EBNLam(x, None, normalizeExpr(body), None)
      case EApp(e1, e2, st) => EApp(normalizeExpr(e1), normalizeExpr(e2), st)
      case ELift(t, to) => ELift(normalizeExpr(t), to)
      case ERun(t) => ERun(normalizeExpr(t))
      case ELet(x, rhs, body) => ELet(x, normalizeExpr(rhs), normalizeExpr(body))
      case ELetRec(f, rhs, body, st) => ELetRec(f, normalizeExpr(rhs), normalizeExpr(body), st)
      case ECond(e1, e2, e3, st) => ECond(normalizeExpr(e1), normalizeExpr(e2), normalizeExpr(e3), st)
      case EBinOp(op, e1, e2, st) => EBinOp(op, normalizeExpr(e1), normalizeExpr(e2), st)
      case EUnaryOp(op, e1, st) => EUnaryOp(op, normalizeExpr(e1), st)
      case EAlloc(e1, st) => EAlloc(normalizeExpr(e1), st)
      case EDeref(e1, st) => EDeref(normalizeExpr(e1), st)
      case EAssign(e1, e2, st) => EAssign(normalizeExpr(e1), normalizeExpr(e2), st)
      case EAscribe(e1, _) => normalizeExpr(e1)
      case ELoc(l) => ELoc(l)
      case EIsApp(e1) => EIsApp(normalizeExpr(e1))
      case ECBNApp(e1, e2) => ECBNApp(normalizeExpr(e1), normalizeExpr(e2))

  private def normalizeValue(v: Value): String =
    v match
      case VUnit => "VUnit"
      case VNum(i) => s"VNum($i)"
      case VFloat(f) => s"VFloat($f)"
      case VBool(b) => s"VBool($b)"
      case VArr(elems) => elems.mkString("VArr(", ",", ")")
      case VLoc(loc) => s"VLoc($loc)"
      case VSClo(st, body, ρ, ς) => s"VSClo($st,${normalizeExpr(body)},$ρ,$ς)"
      case VClo(x, _, body, _, ρ, ς) => s"VClo($x,${normalizeExpr(body)},$ρ,$ς)"
      case VBNClo(x, _, body, _, ρ, ς) => s"VBNClo($x,${normalizeExpr(body)},$ρ,$ς)"
      case VCode(t) => s"VCode(${normalizeExpr(t)})"
      case VThunk(e, ρ, ς) => s"VThunk(${normalizeExpr(e)},$ρ,$ς)"

  protected def testEvalSurface(src: String, expected: Value, opt: Set[String] = Set()): Unit =
    Opt.disableAll
    Opt.enable(opt.toSeq*)
    val (value, _) = eval(parse(src))
    assertEquals(normalizeValue(value), normalizeValue(expected))
}

class Inspection extends SurfaceBase {
  test("is-app-1") {
    val src = """
    let app = lift[2](fun(x: Int @ 2) => x)(lift[2](42))@2 in
    if isApp(app) then lift[2](true) else lift[2](false)
    """
    testEvalSurface(src,
      VCode(
        ELet("x1", ELam("x0", None, EVar("x0"), None),
          ELet("x2", EApp(EVar("x1"), ENum(42), Sta), EBool(true)))))
  }

  test("is-app-2") {
    testEvalSurface("isApp(lift[2](42))", VBool(false))
  }

  test("is-app-conflict") {
    val src = "lift[2](isApp(lift[2](fun(x: Int @ 2) => x)(lift[2](42))@2))"
    testEvalSurface(src,
      VCode(
        ELet("x1", ELam("x0", None, EVar("x0"), None),
          ELet("x2", EApp(EVar("x1"), ENum(42), Sta), EBool(true)))),
      Set("dce"))
    testEvalSurface(src, VCode(EBool(false)), Set("fun-inline", "dce"))
  }
}

class Core extends SurfaceBase {
  private val lamAddSrc = "lift[2](fun(x: Int @ 2) => x +@2 lift[2](1))"
  private val lamMulSrc = "lift[2](fun(y: Int @ 2) => y *@2 lift[2](42))"
  private val lamAddBody = ELet("x1", EBinOp("+", EVar("x0"), ENum(1), Sta), EVar("x1"))
  private val lamAddCode = ELet("x2", ELam("x0", None, lamAddBody, None), EVar("x2"))
  private val lamMulBody = ELet("x5", EBinOp("*", EVar("x4"), ENum(42), Sta), EVar("x5"))
  private val lamMulCode = ELet("x6", ELam("x4", None, lamMulBody, None), EVar("x6"))

  test("lam-app") {
    testEvalSurface(s"$lamAddSrc(lift[2](41))@2",
      VCode(ELet("x2", ELam("x0", None, lamAddBody, None),
        ELet("x3", EApp(EVar("x2"), ENum(41), Sta), EVar("x3")))))
    testEvalSurface(lamAddSrc,
      VCode(lamAddCode))
  }

  test("fun-stage-sugar") {
    val src = "fun@2(x: Int @ 2) => x +@2 lift[2](1)"
    testEvalSurface(src, VCode(lamAddCode))
  }

  test("cond") {
    val src = s"if@2 lift[2](true) then $lamAddSrc(lift[2](10))@2 else $lamMulSrc(lift[2](20))@2"
    testEvalSurface(src,
      VCode(
        ELet("x8",
          ECond(
            EBool(true),
            ELet("x2", ELam("x0", None, lamAddBody, None),
              ELet("x3", EApp(EVar("x2"), ENum(10), Sta), EVar("x3"))),
            ELet("x6", ELam("x4", None, lamMulBody, None),
              ELet("x7", EApp(EVar("x6"), ENum(20), Sta), EVar("x7"))),
            Sta),
          EVar("x8"))))
  }

  test("stage-poly") {
    testEvalSurface("(sfun[s] => lift[s](fun(x: Int @ s) => x +@s lift[s](1))(lift[s](5))@s)[1]", VNum(6))
    testEvalSurface("(sfun[s] => lift[s](fun(x: Int @ s) => x +@s lift[s](1))(lift[s](5))@s)[2]",
      VCode(ELet("x2", ELam("x0", None, lamAddBody, None),
        ELet("x3", EApp(EVar("x2"), ENum(5), Sta), EVar("x3")))))
  }

  test("let-header-sugar") {
    val src = "let add[s] (x: Int @ s) (y: Int @ s) = x +@s y in add[1](2)(3)"
    testEvalSurface(src, VNum(5))
  }

  test("comma-separated let stage binders") {
    val src = "let f[s1, s2] = fun@s1(x: Int @ s2) => x in f[1][1](2)"
    testEvalSurface(src, VNum(2))
  }

  test("comma-separated stage application") {
    val src = "let f[s1, s2] = fun@s1(x: Int @ s2) => x in f[1, 1](2)"
    testEvalSurface(src, VNum(2))
  }

  test("rec") {
    val factSrc =
      "letrec fact: Int -> Int = fun(n: Int): Int => if n <= 1 then 1 else n * fact(n - 1) in fact(5)"
    val powerSrc =
      "letrec power: Int -> Int -> Int = fun(x: Int) => fun(n: Int): Int => if n == 0 then 1 else x * power(x)(n - 1) in power(2)(10)"
    testEvalSurface(factSrc, VNum(120))
    testEvalSurface(powerSrc, VNum(1024))
  }

  test("rec-stage-poly") {
    val runtimeSrc = """
      letrec power: forall[s]. Int @ s -> Int -> Int @ s =
        sfun[s] => fun(x: Int @ s) => fun(n: Int): Int @ s =>
          if n == 0 then lift[s](1) else x *@s power[s](x)(n - 1)
      in power[1](2)(3)
    """

    val codeSrc = """
      letrec power: forall[s]. Int @ s -> Int -> Int @ s =
        sfun[s] => fun(x: Int @ s) => fun(n: Int): Int @ s =>
          if n == 0 then lift[s](1) else x *@s power[s](x)(n - 1)
      in lift[2](fun(x: Code[Int]): Code[Int] => power[2](x)(3))
    """

    testEvalSurface(runtimeSrc, VNum(8))
    testEvalSurface(codeSrc,
      VCode(
        ELet("x4",
          ELam("x0", None,
            ELet("x1", EBinOp("*", EVar("x0"), ENum(1), Sta),
              ELet("x2", EBinOp("*", EVar("x0"), EVar("x1"), Sta),
                ELet("x3", EBinOp("*", EVar("x0"), EVar("x2"), Sta), EVar("x3")))),
            None),
          EVar("x4"))))
  }

  test("rec-imp-stage-poly") {
    val runtimeSrc = """
      letrec impPower: forall[s]. Int @ s -> Int -> Ref[Int@s]@s -> Int @ s =
        sfun[s] => fun(b: Int @ s) => fun(n: Int) => fun(result: Ref[Int@s]@s): Int @ s =>
          if n == 0 then !@s result else let _ = result :=@s b *@s !@s result in impPower[s](b)(n - 1)(result)
      in impPower[1](2)(3)(ref(1))
    """
    val codeSrc = """
      letrec impPower: forall[s]. Int @ s -> Int -> Ref[Int@s]@s -> Int @ s =
        sfun[s] => fun(b: Int @ s) => fun(n: Int) => fun(result: Ref[Int@s]@s): Int @ s =>
          if n == 0 then !@s result else let _ = result :=@s b *@s !@s result in impPower[s](b)(n - 1)(result)
      in lift[2](fun(x: Code[Int]): Code[Int] => impPower[2](x)(3)(ref@2(lift[2](1))))
    """

    testEvalSurface(runtimeSrc, VNum(8))
    testEvalSurface(codeSrc,
      VCode(
        ELet("x12",
          ELam("x0", None,
            ELet("x1", EAlloc(ENum(1), Sta),
              ELet("x2", EDeref(EVar("x1"), Sta),
                ELet("x3", EBinOp("*", EVar("x0"), EVar("x2"), Sta),
                  ELet("x4", EAssign(EVar("x1"), EVar("x3"), Sta),
                    ELet("x5", EDeref(EVar("x1"), Sta),
                      ELet("x6", EBinOp("*", EVar("x0"), EVar("x5"), Sta),
                        ELet("x7", EAssign(EVar("x1"), EVar("x6"), Sta),
                          ELet("x8", EDeref(EVar("x1"), Sta),
                            ELet("x9", EBinOp("*", EVar("x0"), EVar("x8"), Sta),
                              ELet("x10", EAssign(EVar("x1"), EVar("x9"), Sta),
                                ELet("x11", EDeref(EVar("x1"), Sta), EVar("x11")))))))))))),
            None),
          EVar("x12"))))
  }

  test("rec-imp-stage-poly letrec-header-sugar") {
    val runtimeSrc = """
      letrec impPower[s] (b: Int @ s) (n: Int) (result: Ref[Int@s]@s): Int @ s =
        if n == 0 then !@s result else let _ = result :=@s b *@s !@s result in impPower[s](b)(n - 1)(result)
      in impPower[1](2)(3)(ref(1))
    """

    testEvalSurface(runtimeSrc, VNum(8))
  }

  test("stuck") {
    intercept[RuntimeException] {
      eval(parse("let x = ref@2(lift[2](0)) in 10"))
    }
  }

  test("fix-fib") {
    val src = "let fib = fix fib. fun(n: Int): Int => if n <= 1 then 1 else n * fib(n - 1) in fib(5)"
    testEvalSurface(src, VNum(120))
  }

  test("fix-default-stage") {
    val src = "let fib = fix fib. fun(n: Int): Int => if n <= 1 then 1 else n * fib(n - 1) in fib(5)"
    testEvalSurface(src, VNum(120))
  }

  test("letrec-fib") {
    val src = "letrec fib: Int -> Int = fun(n: Int) => if n <= 1 then 1 else n * fib(n - 1) in fib(5)"
    testEvalSurface(src, VNum(120))
  }

  test("fix-second-stage") {
    val src = """
      let fib = fix@2 fib. lift[2](fun(n: Code[Int]): Code[Int] =>
        if@2 n <=@2 lift[2](1) then lift[2](1) else n *@2 fib(n -@2 lift[2](1))@2)
      in fib(lift[2](5))@2
    """

    testEvalSurface(src,
      VCode(
        ELetRec("x0",
          ELet("x7", ELam("x1", None,
            ELet("x2", EBinOp("<=", EVar("x1"), ENum(1), Sta),
              ELet("x6",
                ECond(EVar("x2"), ENum(1),
                  ELet("x3", EBinOp("-", EVar("x1"), ENum(1), Sta),
                    ELet("x4", EApp(EVar("x0"), EVar("x3"), Sta),
                      ELet("x5", EBinOp("*", EVar("x1"), EVar("x4"), Sta), EVar("x5")))),
                  Sta),
                EVar("x6"))),
            None), EVar("x7")),
          ELet("x8", EApp(EVar("x0"), ENum(5), Sta), EVar("x8")), Some(Sta))))
  }

  test("lift-loc") {
    testEvalSurface("lift[2](ref@1(42))", VCode(ELet("x0", ELoc(0), EVar("x0"))))
  }

  test("lift-curry-lam") {
    val src = "lift[2](fun(x: Int @ 2) => lift[2](fun(y: Int @ 2) => x +@2 y))"
    testEvalSurface(src,
      VCode(
        ELet("x4",
          ELam("x0", None,
            ELet("x3",
              ELam("x1", None,
                ELet("x2", EBinOp("+", EVar("x0"), EVar("x1"), Sta), EVar("x2")),
                None),
              EVar("x3")),
            None),
          EVar("x4"))))
  }

  test("run") {
    testEvalSurface("1", VNum(1))
    testEvalSurface("run(lift[2](1))", VNum(1))
    testEvalSurface(lamAddSrc, VCode(lamAddCode))
    testEvalSurface(s"run($lamAddSrc)", VClo("x0", None, lamAddBody, None, Map(), Map()))

    val appSrc = s"let y = $lamAddSrc in y(lift[2](1))@2"
    testEvalSurface(appSrc,
      VCode(ELet("x2", ELam("x0", None, lamAddBody, None),
        ELet("x3", EApp(EVar("x2"), ENum(1), Sta), EVar("x3")))))

    testEvalSurface("!(run(lift[2](ref@1(1))))", VNum(1))
  }
}

class CoreOpt extends SurfaceBase {
  private def vcode(e: Expr): Value = VCode(e)

  private val add2LamSrc = "lift[2](fun(y: Int @ 2) => y +@2 lift[2](2))"

  test("opt-rewriting-1") {
    val src = "let x = lift[2](1) +@2 lift[2](2) in let y = lift[2](1) +@2 lift[2](2) in x *@2 y"
    testEvalSurface(src, vcode(ENum(9)), Set("rewriting"))
  }

  test("opt-rewriting-2") {
    val src = "lift[2](fun(z: Int @ 2) => let x = z +@2 lift[2](2) in let y = lift[2](1) +@2 lift[2](2) in x *@2 y)"
    testEvalSurface(src,
      vcode(
        ELet("x3",
          ELam("x0", None,
            ELet("x1", EBinOp("+", EVar("x0"), ENum(2), Sta),
              ELet("x2", EBinOp("*", EVar("x1"), ENum(3), Sta), EVar("x2"))),
            None),
          EVar("x3"))),
      Set("rewriting"))
  }

  test("opt-dce") {
    val src = "lift[2](fun(y: Int @ 2) => let z = y +@2 lift[2](2) in y)"
    testEvalSurface(src,
      vcode(ELet("x2", ELam("x0", None, EVar("x0"), None), EVar("x2"))),
      Set("dce"))
  }

  test("opt-no-let-lam") {
    val src = s"$add2LamSrc(lift[2](3))@2"
    testEvalSurface(src,
      vcode(
        ELet("x2",
          EApp(ELam("x0", None, ELet("x1", EBinOp("+", EVar("x0"), ENum(2), Sta), EVar("x1")), None), ENum(3), Sta),
          EVar("x2"))),
      Set("no-let-lam"))
  }

  test("opt-app-inline-1") {
    val src = s"$add2LamSrc(lift[2](3))@2"
    testEvalSurface(src,
      vcode(ELet("x2", EBinOp("+", ENum(3), ENum(2), Sta), EVar("x2"))),
      Set("fun-inline", "no-let-lam"))
  }

  test("opt-app-inline-2") {
    val src = s"$add2LamSrc(lift[2](3))@2"
    testEvalSurface(src,
      vcode(ELet("x3", EBinOp("+", ENum(3), ENum(2), Sta), EVar("x3"))),
      Set("fun-inline", "dce"))
  }

  test("opt-app-inline-3") {
    val src = "lift[2](fun(z: Code[Int -> Int]) => z(lift[2](3))@2)"
    testEvalSurface(src,
      vcode(
        ELet("x2",
          ELam("x0", None,
            ELet("x1", EApp(EVar("x0"), ENum(3), Sta), EVar("x1")),
            None),
          EVar("x2"))),
      Set("fun-inline"))
  }

  test("opt-app-inline-4") {
    val src = """
      let a = lift[2](42) +@2 lift[2](42) in
      lift[2](fun(z: Int @ 2) =>
        let f = lift[2](fun(z: Int @ 2) =>
          let x = z +@2 a in
          let y = lift[2](1) +@2 lift[2](2) in
          x *@2 y)
        in f(z)@2)
    """
    testEvalSurface(src,
      vcode(
        ELet("x0", EBinOp("+", ENum(42), ENum(42), Sta),
          ELet("x10",
            ELam("x1", None,
              ELet("x6",
                ELam("x2", None,
                  ELet("x3", EBinOp("+", EVar("x2"), EVar("x0"), Sta),
                    ELet("x4", EBinOp("+", ENum(1), ENum(2), Sta),
                      ELet("x5", EBinOp("*", EVar("x3"), EVar("x4"), Sta), EVar("x5")))),
                  None),
                ELet("x7", EBinOp("+", EVar("x1"), EVar("x0"), Sta),
                  ELet("x8", EBinOp("+", ENum(1), ENum(2), Sta),
                    ELet("x9", EBinOp("*", EVar("x7"), EVar("x8"), Sta), EVar("x9"))))),
              None),
            EVar("x10")))),
      Set("fun-inline"))
  }

  test("opt-app-inline-nested-1") {
    val src = """
      let f1 = lift[2](fun(y: Int @ 2) => y +@2 lift[2](2)) in
      let f2 = lift[2](fun(z: Int @ 2) => f1(z)@2) in
      f2(lift[2](3))@2
    """
    testEvalSurface(src,
      vcode(ELet("x6", EBinOp("+", ENum(3), ENum(2), Sta), EVar("x6"))),
      Set("fun-inline", "dce"))
  }

  test("opt-app-inline-cse") {
    val src = """
      let f1 = lift[2](fun(y: Int @ 2) =>
        (lift[2](42) *@2 lift[2](100)) +@2 (y +@2 lift[2](2))) in
      let r = f1(lift[2](3))@2 in
      let a = lift[2](42) *@2 lift[2](100) in
      r /@2 a
    """

    testEvalSurface(src,
      vcode(
        ELet("x4",
          ELam("x0", None,
            ELet("x1", EBinOp("*", ENum(42), ENum(100), Sta),
              ELet("x2", EBinOp("+", EVar("x0"), ENum(2), Sta),
                ELet("x3", EBinOp("+", EVar("x1"), EVar("x2"), Sta), EVar("x3")))),
            None),
          ELet("x5", EApp(EVar("x4"), ENum(3), Sta),
            ELet("x6", EBinOp("*", ENum(42), ENum(100), Sta),
              ELet("x7", EBinOp("/", EVar("x5"), EVar("x6"), Sta), EVar("x7")))))),
      Set())

    testEvalSurface(src,
      vcode(
        ELet("x4",
          ELam("x0", None,
            ELet("x1", EBinOp("*", ENum(42), ENum(100), Sta),
              ELet("x2", EBinOp("+", EVar("x0"), ENum(2), Sta),
                ELet("x3", EBinOp("+", EVar("x1"), EVar("x2"), Sta), EVar("x3")))),
            None),
          ELet("x5", EBinOp("*", ENum(42), ENum(100), Sta),
            ELet("x6", EBinOp("+", ENum(3), ENum(2), Sta),
              ELet("x7", EBinOp("+", EVar("x5"), EVar("x6"), Sta),
                ELet("x8", EBinOp("*", ENum(42), ENum(100), Sta),
                  ELet("x9", EBinOp("/", EVar("x7"), EVar("x8"), Sta), EVar("x9")))))))),
      Set("fun-inline"))

    testEvalSurface(src,
      vcode(
        ELet("x4",
          ELam("x0", None,
            ELet("x1", EBinOp("*", ENum(42), ENum(100), Sta),
              ELet("x2", EBinOp("+", EVar("x0"), ENum(2), Sta),
                ELet("x3", EBinOp("+", EVar("x1"), EVar("x2"), Sta), EVar("x3")))),
            None),
          ELet("x5", EBinOp("*", ENum(42), ENum(100), Sta),
            ELet("x6", EBinOp("+", ENum(3), ENum(2), Sta),
              ELet("x7", EBinOp("+", EVar("x5"), EVar("x6"), Sta),
                ELet("x8", EBinOp("/", EVar("x7"), EVar("x5"), Sta), EVar("x8"))))))),
      Set("fun-inline", "cse"))

    testEvalSurface(src,
      vcode(
        ELet("x5", EBinOp("*", ENum(42), ENum(100), Sta),
          ELet("x6", EBinOp("+", ENum(3), ENum(2), Sta),
            ELet("x7", EBinOp("+", EVar("x5"), EVar("x6"), Sta),
              ELet("x8", EBinOp("/", EVar("x7"), EVar("x5"), Sta), EVar("x8")))))),
      Set("fun-inline", "cse", "dce"))

    testEvalSurface(src,
      vcode(
        ELet("x3",
          ELam("x0", None,
            ELet("x1", EBinOp("+", EVar("x0"), ENum(2), Sta),
              ELet("x2", EBinOp("+", ENum(4200), EVar("x1"), Sta), EVar("x2"))),
            None),
          ENum(1))),
      Set("fun-inline", "cse", "rewriting"))

    testEvalSurface(src, vcode(ENum(1)), Set("fun-inline", "cse", "rewriting", "dce"))
  }

  test("cse-1") {
    val src = "(lift[2](2) *@2 lift[2](3)) +@2 (lift[2](2) *@2 lift[2](3))"
    testEvalSurface(src,
      vcode(ELet("x0", EBinOp("*", ENum(2), ENum(3), Sta),
        ELet("x1", EBinOp("+", EVar("x0"), EVar("x0"), Sta), EVar("x1")))),
      Set("cse"))
  }

  test("cse-2") {
    val src = "((lift[2](2) *@2 lift[2](3)) +@2 (lift[2](2) *@2 lift[2](3))) /@2 ((lift[2](2) *@2 lift[2](3)) +@2 (lift[2](2) *@2 lift[2](3)))"
    testEvalSurface(src,
      vcode(
        ELet("x0", EBinOp("*", ENum(2), ENum(3), Sta),
          ELet("x1", EBinOp("+", EVar("x0"), EVar("x0"), Sta),
            ELet("x2", EBinOp("/", EVar("x1"), EVar("x1"), Sta), EVar("x2"))))),
      Set("cse"))
  }

  test("cse-lam-1") {
    val src = """
      let f = lift[2](fun(y: Int @ 2) =>
        let z1 = lift[2](2) *@2 lift[2](3) in
        let z2 = lift[2](2) *@2 lift[2](3) in
        y +@2 z2) in
      let x1 = lift[2](2) *@2 lift[2](3) in
      f(lift[2](3))@2
    """
    testEvalSurface(src,
      vcode(
        ELet("x3",
          ELam("x0", None,
            ELet("x1", EBinOp("*", ENum(2), ENum(3), Sta),
              ELet("x2", EBinOp("+", EVar("x0"), EVar("x1"), Sta), EVar("x2"))),
            None),
          ELet("x4", EBinOp("*", ENum(2), ENum(3), Sta),
            ELet("x5", EApp(EVar("x3"), ENum(3), Sta), EVar("x5"))))),
      Set("cse"))
  }

  test("cse-lam-2") {
    val src = """
      let x1 = lift[2](2) *@2 lift[2](3) in
      let f = lift[2](fun(y: Int @ 2) =>
        let z1 = lift[2](2) *@2 lift[2](3) in
        let z2 = lift[2](2) *@2 lift[2](3) in
        y +@2 z2) in
      f(lift[2](3))@2
    """
    testEvalSurface(src,
      vcode(
        ELet("x0", EBinOp("*", ENum(2), ENum(3), Sta),
          ELet("x3",
            ELam("x1", None,
              ELet("x2", EBinOp("+", EVar("x1"), EVar("x0"), Sta), EVar("x2")),
              None),
            ELet("x4", EApp(EVar("x3"), ENum(3), Sta), EVar("x4"))))),
      Set("cse"))
  }

  test("cse-cond-1") {
    val src = "if@2 lift[2](1) ==@2 lift[2](2) then lift[2](2) *@2 lift[2](3) else lift[2](2) *@2 lift[2](3)"
    testEvalSurface(src,
      vcode(
        ELet("x0", EBinOp("==", ENum(1), ENum(2), Sta),
          ELet("x3",
            ECond(EVar("x0"),
              ELet("x1", EBinOp("*", ENum(2), ENum(3), Sta), EVar("x1")),
              ELet("x2", EBinOp("*", ENum(2), ENum(3), Sta), EVar("x2")),
              Sta),
            EVar("x3")))),
      Set("cse"))
  }

  test("cse-cond-2") {
    val src = "let x0 = lift[2](2) *@2 lift[2](3) in if@2 lift[2](1) ==@2 lift[2](2) then lift[2](2) *@2 lift[2](3) else lift[2](2) *@2 lift[2](3)"
    testEvalSurface(src,
      vcode(
        ELet("x0", EBinOp("*", ENum(2), ENum(3), Sta),
          ELet("x1", EBinOp("==", ENum(1), ENum(2), Sta),
            ELet("x2", ECond(EVar("x1"), EVar("x0"), EVar("x0"), Sta), EVar("x2"))))),
      Set("cse"))
  }

  test("cond-simp-1") {
    val src1 = "if@2 lift[2](1) ==@2 lift[2](2) then lift[2](3) *@2 lift[2](4) else lift[2](4) *@2 lift[2](5)"
    val src2 = "if@2 lift[2](2) ==@2 lift[2](2) then lift[2](3) *@2 lift[2](4) else lift[2](4) *@2 lift[2](5)"
    testEvalSurface(src1, vcode(ENum(20)), Set("rewriting", "simp-cond"))
    testEvalSurface(src2, vcode(ENum(12)), Set("rewriting", "simp-cond"))
  }

  test("cond-simp-2") {
    val src1 = """
      lift[2](fun(y: Int @ 2) =>
        let z1 = lift[2](2) *@2 lift[2](3) in
        if@2 z1 ==@2 lift[2](6)
        then y *@2 lift[2](4)
        else y *@2 (y +@2 lift[2](4)))
    """
    val src2 = """
      lift[2](fun(y: Int @ 2) =>
        let z1 = lift[2](2) *@2 lift[2](3) in
        if@2 z1 ==@2 lift[2](7)
        then y *@2 lift[2](4)
        else y *@2 (y +@2 lift[2](4)))
    """

    testEvalSurface(src1,
      vcode(
        ELet("x5",
          ELam("x0", None,
            ELet("x4", EBinOp("*", EVar("x0"), ENum(4), Sta), EVar("x4")),
            None),
          EVar("x5"))),
      Set("rewriting", "simp-cond"))

    testEvalSurface(src2,
      vcode(
        ELet("x6",
          ELam("x0", None,
            ELet("x4", EBinOp("+", EVar("x0"), ENum(4), Sta),
              ELet("x5", EBinOp("*", EVar("x0"), EVar("x4"), Sta), EVar("x5"))),
            None),
          EVar("x6"))),
      Set("rewriting", "simp-cond"))
  }
}

class ADT extends SurfaceBase {
  test("list-length") {
    val src = """
      type List[A] = Nil | Cons(A, List[A]) in
      let length = fix go. fun(xs: List[A]) =>
        match xs with
        | Nil => 0
        | Cons(_, ys) => 1 + go(ys)
      in
      length(Cons[Int](1, Cons[Int](2, Cons[Int](3, Nil[Int]))))
    """
    testEvalSurface(src, VNum(3))
  }

  test("tree-size") {
    val src = """
      type Tree[A] = Leaf | Node(Tree[A], A, Tree[A]) in
      let size = fix go. fun(t: Tree[A]) =>
        match t with
        | Leaf => 0
        | Node(l, _, r) => 1 + go(l) + go(r)
      in
      size(Node[Int](Node[Int](Leaf[Int], 1, Leaf[Int]), 2, Leaf[Int]))
    """
    testEvalSurface(src, VNum(2))
  }

  test("option-get-or-else") {
    val src = """
      type Option[A] = None | Some(A) in
      let getOrElse = fun(o: Option[Int]) => fun(d: Int) =>
        match o with
        | None => d
        | Some(x) => x
      in
      getOrElse(Some[Int](42))(0)
    """
    testEvalSurface(src, VNum(42))
  }

  test("list-length with a stage parameter") {
    val src = """
      type List[A, s] = Nil | Cons(A@s, List[A, s]) in
      let length = fix go. fun(xs: List[A]) =>
        match xs with
        | Nil => 0
        | Cons(_, ys) => 1 + go(ys)
      in
      length(Cons[Int, 1](1, Cons[Int, 1](2, Cons[Int, 1](3, Nil[Int, 1]))))
    """
    testEvalSurface(src, VNum(3))
  }
}

/** §5.2 staged streams, core data structures. */
trait Stream52Base extends SurfaceBase {
  // LMS: (R[IntRef], R[Array[α]]) as of_arr's state.
  protected val pairDecl: String =
    "type Pair[A, B] = MkPair(A, B) in"

  // LMS:
  //   sealed trait stream_shape[+α, +ζ]
  //   case object Nil
  //   case class Cons[α, ζ](a: α, rest: ζ)
  protected val streamShapeDecl: String =
    "type StreamShape[A, B] = Nil | Cons(A, B) in"

  // LMS:
  //   trait st_stream[R[+_], α] {
  //     type σ
  //     def init[ω](k: σ => R[ω]): R[ω]
  //     def step[ω](s: σ)(k: stream_shape[R[α], Unit] => R[ω]): R[ω]
  //   }
  // Instar: ∃S. init × step, with R[α] = α @ s.
  protected val stStreamDecl: String = """
    type StStream[A, s] = MkStStream(
      exists[S]. Pair[
        (forall[W]. (S -> W @ s) -> W @ s),
        (forall[W]. S -> (StreamShape[A @ s, Unit] -> W @ s) -> W @ s)
      ]
    ) in
  """

  // LMS:
  //   def incr[R[+_]](r: R[IntRef]): R[Unit]
  protected val incrDecl: String = """
  let incr[s](r: Ref[Int @ s] @ s): Unit @ s =
    r :=@s (!@s r +@s lift[s](1)) in
  """

  // LMS:
  /*
  def of_arr[R[+_], α: Manifest](arr: R[Array[α]]): st_stream[R, α] =
    new st_stream[R, α] {
      type σ = (R[IntRef], R[Array[α]])

      def init[ω: Manifest](k: σ => R[ω]): R[ω] = k((ref[R](0), arr))

      def step[ω: Manifest](s: σ)(k: stream_shape[R[α], Unit] => R[ω]): R[ω] = {
        val (i, a) = s
        iff[R, ω](lt[R](read[R](i), length[R, α](a))) {
          val el = at[R, α](a, read[R](i))
          incr[R](i)
          k(stream_shape.Cons(el, ()))
        } {
          k(stream_shape.Nil)
        }
      }
    }
  */
  protected val ofArrDecl: String = """
  let of_arr[A, s](arr: Array[A] @ s): StStream[A, s] =
    let init[W](k: Pair[Ref[Int @ s] @ s, Array[A] @ s] -> W @ s): W @ s =
      k(MkPair[Ref[Int @ s] @ s, Array[A] @ s](ref@s(lift[s](0)), arr)) in

    let step[W](state: Pair[Ref[Int @ s] @ s, Array[A] @ s])
        (k: StreamShape[A @ s, Unit] -> W @ s): W @ s =
      match state with
      | MkPair(i, a) =>
        if@s (!@s i <@s len@s(a)) then
          let el = get@s(a, !@s i) in
          let _ = incr[s](i) in
          k(Cons[A@s, Unit](el, ()))
        else
          k(Nil[A@s, Unit]) in

    MkStStream[A, s](pack [
      Pair[Ref[Int @ s] @ s, Array[A] @ s],
      MkPair[
        forall[W]. (Pair[Ref[Int @ s] @ s, Array[A] @ s] -> W@s) -> W@s,
        forall[W]. Pair[Ref[Int @ s] @ s, Array[A] @ s] -> (StreamShape[A@s, Unit] -> W@s) -> W@s
      ](init, step)
    ]) in
  """

  // LMS:
  /*
  def map[R[+_], α: Manifest, β: Manifest](f: R[α] => R[β])(str: st_stream[R, α]): st_stream[R, β] =
    new st_stream[R, β] {
      type σ = str.σ

      def init[ω: Manifest](k: σ => R[ω]): R[ω] = str.init[ω](k)

      def step[ω: Manifest](s: σ)(k: stream_shape[R[β], Unit] => R[ω]): R[ω] =
        str.step[ω](s) {
          case stream_shape.Nil        => k(stream_shape.Nil)
          case stream_shape.Cons(a, u) => k(stream_shape.Cons(f(a), u))
        }
    }
  */
  protected val mapDecl: String = """
  let map[A, B, s](f: A @ s -> B @ s)(str: StStream[A, s]): StStream[B, s] =
    match str with
    | MkStStream(packed) =>
      unpack [S, repr] = packed in
      match repr with
      | MkPair(init, step) =>
        let step2[W](state: S)(k: StreamShape[B @ s, Unit] -> W @ s): W @ s =
          step[W](state)(fun(shape: StreamShape[A @ s, Unit]) =>
            match shape with
            | Nil => k(Nil[B@s, Unit])
            | Cons(a, u) => k(Cons[B@s, Unit](f(a), u))) in
        MkStStream[B, s](pack [
          S,
          MkPair[
            forall[W]. (S -> W@s) -> W@s,
            forall[W]. S -> (StreamShape[B@s, Unit] -> W@s) -> W@s
          ](init, step2)
        ]) in
  """

  // LMS:
  /*
  def fold[R[+_], α: Manifest, ζ: Manifest](f: (R[ζ], R[α]) => R[ζ], z: R[ζ])(str: st_stream[R, α]): R[ζ] =
    str.init[ζ] { (s: str.σ) =>
      lazy val loop: R[ζ => ζ] = fun[R, ζ, ζ] { (z: R[ζ]) =>
        str.step[ζ](s) {
          case stream_shape.Nil        => z
          case stream_shape.Cons(a, _) => app[R, ζ, ζ](loop, f(z, a))
        }
      }
      app[R, ζ, ζ](loop, z)
    }
  */
  protected val foldDecl: String = """
  let fold[A, Z, s](f: Z @ s -> A @ s -> Z @ s)(z: Z @ s)(str: StStream[A, s]): Z @ s =
    match str with
    | MkStStream(packed) =>
      unpack [S, repr] = packed in
      match repr with
      | MkPair(init, step) =>
        init[Z](fun(state: S) =>
          let loop = fix@s go. lift[s](fun(acc: Z @ s): Z @ s =>
            step[Z](state)(fun(shape: StreamShape[A @ s, Unit]) =>
              match shape with
              | Nil => acc
              | Cons(a, _) => go(f(acc)(a))@s))
          in loop(z)@s) in
  """

  // LMS:
  /*
  def sumOfSquares[R[+_]](arr: R[Array[Int]])(implicit S: Stream52Cast): R[Int] = {
    val str = S.map[R, Int, Int]((x: R[Int]) => S.times[R](x, x))(S.of_arr[R, Int](arr))
    S.fold[R, Int, Int]((z: R[Int], a: R[Int]) => S.plus[R](z, a), S.int[R](0))(str)
  }
  */
  protected val sumOfSquaresDecl: String = """
  let sumOfSquares[s]: (Array[Int] -> Int) @ s =
    lift[s](fun(arr: Array[Int] @ s): Int @ s =>
      let arr = map[Int, Int, s](fun(x: Int @ s) => x *@s x)(of_arr[Int, s](arr)) in
      let res = fold[Int, Int, s](fun(acc: Int @ s) => fun(x: Int @ s) => acc +@s x)(lift[s](0))(arr) in
      res) in
  """

  protected val iotaDecl: String = """
  let iota = fun(n: Int) =>
    let a = alloc(n, 0) in
    let loop = fix go. fun(i: Int) =>
      if i < n then let _ = set(a, i, i + 1) in go(i + 1) else a
    in
    loop(0) in
  """

  protected def stream52(decls: String*)(body: String): String =
    decls.map(_.trim).mkString("\n") + "\n" + body
}

class Stream52 extends Stream52Base {
  test("elaboration of the stream index increment") {
    val typed = instar.typing.elaborate(parse(stream52(incrDecl)("incr")))
    assertEquals(instar.pretty.expr(typed),
      "let incr[$s0] (r: Ref[Int @ $s0] @ $s0): Unit @ $s0 = r :=@$s0 !@$s0 r +@$s0 lift[$s0](1) in incr")
  }

  test("Pair is the product of two values") {
    val src = stream52(pairDecl)("""
      match MkPair[Int, Int](1, 2) with
      | MkPair(x, y) => x + y
    """)
    testEvalSurface(src, VNum(3))
  }

  test("StreamShape is Nil | Cons of the element and the rest") {
    val src = stream52(streamShapeDecl)("""
      match Cons[Int, Unit](42, ()) with
      | Nil => 0
      | Cons(x, _) => x
    """)
    testEvalSurface(src, VNum(42))
  }

  test("of_arr yields elements in order, advances, then terminates") {
    val src = stream52(pairDecl, streamShapeDecl, stStreamDecl, incrDecl, ofArrDecl)("""
      let a = alloc(2, 0) in
      let _ = set(a, 0, 7) in
      let _ = set(a, 1, 8) in
      let str = of_arr[Int, 1](a) in
      match str with
      | MkStStream(packed) =>
        unpack [S, repr] = packed in
        match repr with
        | MkPair(init, step) =>
          init[Int](fun(s: S) =>
            step[Int](s)(fun(shape1: StreamShape[Int, Unit]) =>
              match shape1 with
              | Nil => 0
              | Cons(x, _) =>
                step[Int](s)(fun(shape2: StreamShape[Int, Unit]) =>
                  match shape2 with
                  | Nil => x
                  | Cons(y, _) =>
                    step[Int](s)(fun(shape3: StreamShape[Int, Unit]) =>
                      match shape3 with
                      | Nil => x * 10 + y
                      | Cons(_, _) => 0))))
    """)
    testEvalSurface(src, VNum(78))
  }

  test("map transforms yielded elements") {
    val src = stream52(pairDecl, streamShapeDecl, stStreamDecl, incrDecl, ofArrDecl, mapDecl)("""
      let a = alloc(2, 0) in
      let _ = set(a, 0, 7) in
      let _ = set(a, 1, 8) in
      let str = of_arr[Int, 1](a) in
      let mapped = map[Int, Int, 1](fun(x: Int) => x + 1)(str) in
      match mapped with
      | MkStStream(packed) =>
        unpack [S, repr] = packed in
        match repr with
        | MkPair(init, step) =>
          init[Int](fun(s: S) =>
            step[Int](s)(fun(shape1: StreamShape[Int, Unit]) =>
              match shape1 with
              | Nil => 0
              | Cons(x, _) =>
                step[Int](s)(fun(shape2: StreamShape[Int, Unit]) =>
                  match shape2 with
                  | Nil => x
                  | Cons(y, _) =>
                    step[Int](s)(fun(shape3: StreamShape[Int, Unit]) =>
                      match shape3 with
                      | Nil => x * 10 + y
                      | Cons(_, _) => 0))))
    """)
    testEvalSurface(src, VNum(89))
  }

  test("sum of squares at stage 1") {
    val src = stream52(
      pairDecl,
      streamShapeDecl,
      stStreamDecl,
      incrDecl,
      ofArrDecl,
      mapDecl,
      foldDecl,
      sumOfSquaresDecl,
      iotaDecl,
    )("""
      let a = iota(10) in
      sumOfSquares[1](a)
    """)
    testEvalSurface(src, VNum(385))
  }

  test("stage-2 sum of squares fuses") {
    val src = stream52(
      pairDecl,
      streamShapeDecl,
      stStreamDecl,
      incrDecl,
      ofArrDecl,
      mapDecl,
      foldDecl,
      sumOfSquaresDecl,
    )("""
      sumOfSquares[2]
    """)
    val (value, _) = eval(parse(src))
    val code = instar.pretty.value(value)
    // LMS (Stream52Suite / Stream52CastSuite, §5.2):
    /*
    class Snippet() extends (Array[Int] => Int) {
      def apply(x0: Array[Int]): Int = {
        var x1: scala.runtime.IntRef = null.asInstanceOf[scala.runtime.IntRef]
        var x2: Function1[Int, Int] = null.asInstanceOf[Function1[Int, Int]]
        var x3: Int = null.asInstanceOf[Int]
        x1 = new scala.runtime.IntRef(0)
        x2 = x4
        x3 = x0.length
        def x4(x5: Int): Int = if (x1.elem < x3) {
          val x6 = x0(x1.elem)
          x1.elem = (x1.elem + 1)
          x2(x5 + x6 * x6)
        } else x5
        x4(0)
      }
    }
    */
    val expected =
      """|let x18 (x0) =
         |  let x1 = ref(0) in
         |  letrec x2 = let x16 (x3) =
         |    let x4 = ! x1 in
         |    let x5 = len(x0) in
         |    let x6 = x4 < x5 in
         |    let x15 = if x6 then
         |      let x7 = ! x1 in
         |      let x8 = get(x0, x7) in
         |      let x9 = ! x1 in
         |      let x10 = x9 + 1 in
         |      let x11 = x1 := x10 in
         |      let x12 = x8 * x8 in
         |      let x13 = x3 + x12 in
         |      let x14 = x2 x13 in x14
         |    else
         |      x3
         |    in x15
         |  in x16
         |  in
         |  let x17 = x2 0 in x17
         |in x18""".stripMargin
    assertEquals(code, expected)
  }

  test("stage-2 sum of squares runs on an array") {
    val src = stream52(
      pairDecl,
      streamShapeDecl,
      stStreamDecl,
      incrDecl,
      ofArrDecl,
      mapDecl,
      foldDecl,
      sumOfSquaresDecl,
      iotaDecl,
    )("""
      let a = iota(10) in
      let squares = run(sumOfSquares[2]) in
      squares(a)
    """)
    testEvalSurface(src, VNum(385))
  }
}

/** §FFT radix-2 FFT. */
trait FFTBase extends SurfaceBase {
  // LMS: `Array.tabulate`.
  protected val tabulateDecl: String = """
  let tabulate[A] = fun(n: Int) => fun(f: Int -> A) =>
    let out = alloc(n, f(0)) in
    let loop = fix go. fun(i: Int) =>
      if i < n - 1 then let _ = set(out, i + 1, f(i + 1)) in go(i + 1) else out
    in loop(0) in
  """

  // LMS: case class Complex[R[+_]](re: R[Double], im: R[Double])
  protected val complexDecl: String =
    "type Complex[s] = MkComplex(Float @ s, Float @ s) in"

  // LMS: (Array[Complex[R]], Array[Complex[R]]) as split_even_odd's result.
  protected val pairDecl: String =
    "type Pair[A, B] = MkPair(A, B) in"

  // LMS:
  //   private def series(x2: Double, d: Double, left: Int, term: Double, acc: Double): Double =
  //     if (left < 1) acc
  //     else {
  //       val next = (0.0 - term * x2) / (d * (d + 1.0))
  //       series(x2, d + 2.0, left - 1, next, acc + next)
  //     }
  protected val seriesDecl: String = """
  let series = fix go. fun(x2: Float) => fun(d: Float) => fun(left: Int) => fun(term: Float) => fun(acc: Float) =>
    if left < 1 then acc
    else
      let next = (0.0 - term * x2) / (d * (d + 1.0)) in
      go(x2)(d + 2.0)(left - 1)(next)(acc + next) in
  """

  // LMS:
  //   private def sinSeries(x: Double): Double = series(x * x, 2.0, 7, x, x)
  //   private def cosSeries(x: Double): Double = series(x * x, 1.0, 7, 1.0, 1.0)
  protected val sineSeriesDecl: String = """
  let sinSeries = fun(x: Float) => series(x * x)(2.0)(7)(x)(x) in
  let cosSeries = fun(x: Float) => series(x * x)(1.0)(7)(1.0)(1.0) in
  """

  // LMS: `val PI = 3.141592653589793`.
  protected val piDecl: String =
    "let pi = 3.141592653589793 in"

  // LMS:
  //   def sin(x: Double): Double =
  //     if (x < 0.0) 0.0 - sin(0.0 - x)
  //     else if (x > PI) 0.0 - sin(x - PI)
  //     else if (x > PI / 2) sin(PI - x)
  //     else if (x > PI / 4) cosSeries(PI / 2 - x)
  //     else sinSeries(x)
  //
  //   def cos(x: Double): Double = sin(x + PI / 2)
  protected val sineDecl: String = """
  let sin = fix go. fun(x: Float) =>
    if x < 0.0 then 0.0 - go(0.0 - x)
    else if x > pi then 0.0 - go(x - pi)
    else if x > pi / 2.0 then go(pi - x)
    else if x > pi / 4.0 then cosSeries(pi / 2.0 - x)
    else sinSeries(x) in

  let cos = fun(x: Float) => sin(x + pi / 2.0) in
  """

  // LMS:
  //   def omega[R[+_]](k: Int, n: Int): Complex[R] = {
  //     val angle = 0.0 - 2.0 * PI * k / n
  //     Complex(num[R](cos(angle)), num[R](sin(angle)))
  //   }
  protected val omegaDecl: String = """
  let omega[s] = fun(k: Int) => fun(n: Int) =>
    let angle = 0.0 - 2.0 * pi * toFloat(k) / toFloat(n) in
    MkComplex[s](lift[s](cos(angle)), lift[s](sin(angle))) in
  """

  // LMS:
  //   private def splitEvenOdd[R[+_]](xs: Array[Complex[R]]): (Array[Complex[R]], Array[Complex[R]]) =
  //     (Array.tabulate(xs.length / 2)(i => xs(2 * i)),
  //      Array.tabulate(xs.length / 2)(i => xs(2 * i + 1)))
  protected val splitEvenOddDecl: String = """
  let splitEvenOdd[s](xs: Array[Complex[s]])
      : Pair[Array[Complex[s]], Array[Complex[s]]] =
    MkPair[Array[Complex[s]], Array[Complex[s]]](tabulate[Complex[s]](len(xs) / 2)(fun(i: Int) => get(xs, 2 * i)),
         tabulate[Complex[s]](len(xs) / 2)(fun(i: Int) => get(xs, 2 * i + 1))) in
  """

  // LMS:
  //   private def butterfly[R[+_]](e: Array[Complex[R]], o: Array[Complex[R]], n: Int): Array[Complex[R]] = {
  //     val out = new Array[Complex[R]](n)
  //     def loop(k: Int): Unit =
  //       if (k < n / 2) {
  //         val w = omega[R](k, n)
  //         val er = e(k).re; val ei = e(k).im
  //         val or = o(k).re; val oi = o(k).im
  //         val zr = sub[R](mul[R](w.re, or), mul[R](w.im, oi))
  //         val zi = add[R](mul[R](w.re, oi), mul[R](w.im, or))
  //         out(k) = Complex(add[R](er, zr), add[R](ei, zi))
  //         out(k + n / 2) = Complex(sub[R](er, zr), sub[R](ei, zi))
  //         loop(k + 1)
  //       }
  //     loop(0)
  //     out
  //   }
  protected val butterflyDecl: String = """
  let butterfly[s](e: Array[Complex[s]])(o: Array[Complex[s]])
      (n: Int): Array[Complex[s]] =
    let out = alloc(n, get(e, 0)) in
    let loop = fix go. fun(k: Int) =>
      if k < n / 2 then
        match omega[s](k)(n) with
        | MkComplex(wRe, wIm) =>
          match get(e, k) with
          | MkComplex(er, ei) =>
            match get(o, k) with
            | MkComplex(or, oi) =>
              let zr = wRe *@s or -@s wIm *@s oi in
              let zi = wRe *@s oi +@s wIm *@s or in
              let _ = set(out, k, MkComplex[s](er +@s zr, ei +@s zi)) in
              let _ = set(out, k + n / 2, MkComplex[s](er -@s zr, ei -@s zi)) in
              go(k + 1)
      else () in
    let _ = loop(0) in
    out in
  """

  // LMS:
  //   def fft[R[+_]](xs: Array[Complex[R]]): Array[Complex[R]] =
  //     if (xs.length == 1) xs
  //     else {
  //       val (ev, od) = splitEvenOdd[R](xs)
  //       butterfly[R](fft[R](ev), fft[R](od), xs.length)
  //     }
  protected val fftSplitDecl: String = """
  let fftSplit[s] = fix go. fun(xs: Array[Complex[s]]) =>
    if len(xs) == 1 then xs
    else
      match splitEvenOdd[s](xs) with
      | MkPair(ev, od) => butterfly[s](go(ev))(go(od))(len(xs))
    in
  """

  // LMS:
  //   private def load[R[+_]](x: R[Array[Double]], n: Int): Array[Complex[R]] =
  //     Array.tabulate(n)(i => Complex(get[R](x, 2 * i), get[R](x, 2 * i + 1)))
  protected val deinterleaveDecl: String = """
  let deinterleave[s](x: Array[Float] @ s)(n: Int): Array[Complex[s]] =
    tabulate[Complex[s]](n)(fun(i: Int) =>
      MkComplex[s](get@s(x, lift[s](2 * i)), get@s(x, lift[s](2 * i + 1)))) in
  """

  // LMS:
  //   private def store[R[+_]](out: R[Array[Double]], ys: Array[Complex[R]], n: Int): Unit = {
  //     def loop(i: Int): Unit =
  //       if (i < n) {
  //         set[R](out, 2 * i, ys(i).re)
  //         set[R](out, 2 * i + 1, ys(i).im)
  //         loop(i + 1)
  //       }
  //     loop(0)
  //   }
  protected val interleaveDecl: String = """
  let interleave[s](out: Array[Float] @ s)(ys: Array[Complex[s]])(n: Int): Unit =
    let loop = fix go. fun(i: Int) =>
      if i < n then
        match get(ys, i) with
        | MkComplex(re, im) =>
          let _ = set@s(out, lift[s](2 * i), re) in
          let _ = set@s(out, lift[s](2 * i + 1), im) in
          go(i + 1)
      else ()
    in loop(0) in
  """

  // LMS:
  //   def fftInterleaved[R[+_]](x: R[Array[Double]], n: Int): R[Array[Double]] = {
  //     store[R](x, fft[R](load[R](x, n)), n)
  //     x
  //   }
  //   `StagedFFT2` .. `StagedFFT128`: `snippet(x) = fftInterleaved[Rep](x, n)`.
  protected val fftDecl: String = """
  let fft[s] = fun(n: Int) =>
    lift[s](fun(arr: Array[Float] @ s): Array[Float] @ s =>
      let ys = fftSplit[s](deinterleave[s](arr)(n)) in
      let _ = interleave[s](arr)(ys)(n) in
      arr) in
  """

  protected def fftSource(decls: String*)(body: String): String =
    decls.map(_.trim).mkString("\n") + "\n" + body
}

class FFT extends FFTBase {
  import org.apache.commons.math3.complex.{Complex as JComplex}
  import org.apache.commons.math3.transform.{DftNormalization, FastFourierTransformer, TransformType}

  /** Apache Commons Math's forward FFT of the interleaved ramp `0, 1, ..., 7`. */
  private val rampFFT: Value =
    val xs = Array.tabulate(4)(j => JComplex(2 * j, 2 * j + 1))
    val out = FastFourierTransformer(DftNormalization.STANDARD)
      .transform(xs, TransformType.FORWARD)
    VArr(out.flatMap(c => Array(c.getReal, c.getImaginary)).map[Value](VFloat.apply))

  test("the 4-point FFT of a ramp, unstaged") {
    val src = fftSource(
      complexDecl,
      pairDecl,
      tabulateDecl,
      seriesDecl,
      sineSeriesDecl,
      piDecl,
      sineDecl,
      omegaDecl,
      splitEvenOddDecl,
      butterflyDecl,
      fftSplitDecl,
      deinterleaveDecl,
      interleaveDecl,
      fftDecl,
    )("""
      let a = tabulate[Float](8)(fun(i: Int) => toFloat(i)) in
      fft[1](4)(a)
    """)
    testEvalSurface(src, rampFFT)
  }

  test("the 4-point FFT of a ramp, staged") {
    val src = fftSource(
      complexDecl,
      pairDecl,
      tabulateDecl,
      seriesDecl,
      sineSeriesDecl,
      piDecl,
      sineDecl,
      omegaDecl,
      splitEvenOddDecl,
      butterflyDecl,
      fftSplitDecl,
      deinterleaveDecl,
      interleaveDecl,
      fftDecl,
    )("""
      let a = tabulate[Float](8)(fun(i: Int) => toFloat(i)) in
      let f = run(fft[2](4)) in
      f(a)
    """)
    testEvalSurface(src, rampFFT)
  }

  test("staged: the 4-point FFT is straight-line butterflies, in place") {
    val expected =
      """|let x57 (x0) =
         |  let x1 = get(x0, 0) in
         |  let x2 = get(x0, 1) in
         |  let x3 = get(x0, 2) in
         |  let x4 = get(x0, 3) in
         |  let x5 = get(x0, 4) in
         |  let x6 = get(x0, 5) in
         |  let x7 = get(x0, 6) in
         |  let x8 = get(x0, 7) in
         |  let x9 = 1.0 * x5 in
         |  let x10 = 0.0 * x6 in
         |  let x11 = x9 - x10 in
         |  let x12 = 1.0 * x6 in
         |  let x13 = 0.0 * x5 in
         |  let x14 = x12 + x13 in
         |  let x15 = x1 + x11 in
         |  let x16 = x2 + x14 in
         |  let x17 = x1 - x11 in
         |  let x18 = x2 - x14 in
         |  let x19 = 1.0 * x7 in
         |  let x20 = 0.0 * x8 in
         |  let x21 = x19 - x20 in
         |  let x22 = 1.0 * x8 in
         |  let x23 = 0.0 * x7 in
         |  let x24 = x22 + x23 in
         |  let x25 = x3 + x21 in
         |  let x26 = x4 + x24 in
         |  let x27 = x3 - x21 in
         |  let x28 = x4 - x24 in
         |  let x29 = 1.0 * x25 in
         |  let x30 = 0.0 * x26 in
         |  let x31 = x29 - x30 in
         |  let x32 = 1.0 * x26 in
         |  let x33 = 0.0 * x25 in
         |  let x34 = x32 + x33 in
         |  let x35 = x15 + x31 in
         |  let x36 = x16 + x34 in
         |  let x37 = x15 - x31 in
         |  let x38 = x16 - x34 in
         |  let x39 = 0.0 * x27 in
         |  let x40 = -1.0 * x28 in
         |  let x41 = x39 - x40 in
         |  let x42 = 0.0 * x28 in
         |  let x43 = -1.0 * x27 in
         |  let x44 = x42 + x43 in
         |  let x45 = x17 + x41 in
         |  let x46 = x18 + x44 in
         |  let x47 = x17 - x41 in
         |  let x48 = x18 - x44 in
         |  let x49 = set(x0, 0, x35) in
         |  let x50 = set(x0, 1, x36) in
         |  let x51 = set(x0, 2, x45) in
         |  let x52 = set(x0, 3, x46) in
         |  let x53 = set(x0, 4, x37) in
         |  let x54 = set(x0, 5, x38) in
         |  let x55 = set(x0, 6, x47) in
         |  let x56 = set(x0, 7, x48) in x0
         |in x57""".stripMargin
    val src = fftSource(
      complexDecl,
      pairDecl,
      tabulateDecl,
      seriesDecl,
      sineSeriesDecl,
      piDecl,
      sineDecl,
      omegaDecl,
      splitEvenOddDecl,
      butterflyDecl,
      fftSplitDecl,
      deinterleaveDecl,
      interleaveDecl,
      fftDecl,
    )("""
      fft[2](4)
    """)
    val (value, _) = eval(parse(src))
    assertEquals(instar.pretty.value(value), expected)
  }
}

/** §Futamura's first projection: `program` is known, `input` stays dynamic. */
trait FutamuraBase extends SurfaceBase {
  // LMS:
  //   sealed trait Expr
  //   case class Lit(n: Int) | Var(index: Int) | Add | Sub | Mul
  //   case class IfZ(cond, yes, no) | Let(rhs, body) | Call(fid: Int, arg)
  // `Call` counts back from the defining function, like `Var` from its binder.
  protected val exprDecl: String = """
  type Expr = Lit(Int) | Var(Int) | Add(Expr, Expr) | Sub(Expr, Expr)
    | Mul(Expr, Expr) | IfZ(Expr, Expr, Expr) | Let(Expr, Expr)
    | Call(Int, Expr) in
  """

  // LMS: `env: List[R[Int]]`, a staging time list; `Var` is a de Bruijn index.
  protected val listDecl: String =
    "type List[A] = Nil | Cons(A, List[A]) in"

  // LMS: case class Program(defs: List[Expr], entry: Int)
  // `entry` counts back from the last definition.
  protected val programDecl: String =
    "type Program = MkProgram(List[Expr], Int) in"

  // LMS: `case Var(i) => env(i)`; the index is in range, so no `Nil` case.
  protected val lookupDecl: String = """
  let lookup[A] : Int -> List[A] -> A =
    fix go. fun(i: Int) => fun(xs: List[A]): A =>
      match xs with
      | Cons(x, rest) => if i == 0 then x else go(i - 1)(rest) in
  """

  // LMS:
  //   def eval[R[+_]](expr: Expr, env: List[R[Int]], table: List[R[Int => Int]]): R[Int]
  //   case Call(fid, arg) => table(fid)(eval[R](arg, env, table))
  // `fid` counts back from the head of the table, the definition being built.
  protected val evalDecl: String = """
  let eval[s] : Expr -> List[Int @ s] -> List[(Int -> Int) @ s] -> Int @ s =
    fix go. fun(e: Expr) => fun(env: List[Int @ s]) =>
      fun(table: List[(Int -> Int) @ s]): Int @ s =>
        match e with
        | Lit(n) => lift[s](n)
        | Var(i) => lookup[Int @ s](i)(env)
        | Add(a, b) =>
          let lhs = go(a)(env)(table) in
          let rhs = go(b)(env)(table) in
          lhs +@s rhs
        | Sub(a, b) =>
          let lhs = go(a)(env)(table) in
          let rhs = go(b)(env)(table) in
          lhs -@s rhs
        | Mul(a, b) =>
          let lhs = go(a)(env)(table) in
          let rhs = go(b)(env)(table) in
          lhs *@s rhs
        | IfZ(c, y, n) =>
          let cond = go(c)(env)(table) in
          if@s (cond ==@s lift[s](0)) then go(y)(env)(table) else go(n)(env)(table)
        | Let(rhs, rest) =>
          let value = go(rhs)(env)(table) in
          go(rest)(Cons[Int@s](value, env))(table)
        | Call(fid, arg) =>
          let callee = lookup[(Int -> Int) @ s](fid)(table) in
          let value = go(arg)(env)(table) in
          callee(value)@s in
  """

  // LMS:
  //   def buildFunTable[R[+_]](defs: List[Expr]): List[R[Int => Int]] = {
  //     def loop(remaining: List[Expr], previous: List[R[Int => Int]]): ... =
  //       remaining match {
  //         case Nil => previous
  //         case body :: rest =>
  //           def self: R[Int => Int] =
  //             lam[R, Int, Int](x => eval[R](body, List(x), self :: previous))
  //           loop(rest, self :: previous)
  //       }
  //     loop(defs, Nil)
  //   }
  protected val buildFunTableDecl: String = """
  let buildFunTable[s] : List[Expr] -> List[(Int -> Int) @ s] =
    fun(defs: List[Expr]) =>
      let loop : List[Expr] -> List[(Int -> Int) @ s] -> List[(Int -> Int) @ s] =
        fix go. fun(remaining: List[Expr]) =>
          fun(previous: List[(Int -> Int) @ s]) =>
            match remaining with
            | Nil => previous
            | Cons(body, rest) =>
              let f =
                fix@s self. lift[s](fun(x: Int @ s): Int @ s =>
                  eval[s](body)(Cons[Int@s](x, Nil[Int@s]))(Cons[(Int@s -> Int@s)@s](self, previous))) in
              go(rest)(Cons[(Int@s -> Int@s)@s](f, previous))
      in loop(defs)(Nil[(Int@s -> Int@s)@s]) in
  """

  // LMS:
  //   def run[R[+_]](program: Program, input: R[Int]): R[Int] =
  //     app[R, Int, Int](buildFunTable[R](program.defs)(program.entry), input)
  // `run` is a surface keyword, hence `evalProgram`.
  protected val evalProgramDecl: String = """
  let evalProgram[s] : Program -> (Int -> Int) @ s =
    fun(program: Program) =>
      match program with
      | MkProgram(defs, entry) =>
        let table = buildFunTable[s](defs) in
        lookup[(Int -> Int) @ s](entry)(table) in
  """

  // LMS: `f0(n) = ifz n then 1 else n * f0(n - 1)`.
  protected val factorialDecl: String = """
  let factorial : Program =
    MkProgram(Cons[Expr](IfZ(Var(0), Lit(1), Mul(Var(0), Call(0, Sub(Var(0), Lit(1))))), Nil[Expr]), 0) in
  """

  // LMS: `f0(n) = ifz n then 0 else ifz (n - 1) then 1 else f0(n-1) + f0(n-2)`.
  protected val fibonacciDecl: String = """
  let fibonacci : Program =
    MkProgram(Cons[Expr](IfZ(Var(0), Lit(0), IfZ(Sub(Var(0), Lit(1)), Lit(1),
      Add(Call(0, Sub(Var(0), Lit(1))), Call(0, Sub(Var(0), Lit(2)))))), Nil[Expr]), 0) in
  """

  protected def futamuraSource(decls: String*)(body: String): String =
    decls.map(_.trim).mkString("\n") + "\n" + body
}

class Futamura extends FutamuraBase {
  test("the first projection, unstaged: factorial") {
    val src = futamuraSource(
      exprDecl,
      listDecl,
      programDecl,
      lookupDecl,
      evalDecl,
      buildFunTableDecl,
      evalProgramDecl,
      factorialDecl,
    )("""
      let f = evalProgram[1](factorial) in
      f(5)
    """)
    testEvalSurface(src, VNum(120))
  }

  test("the first projection, unstaged: fibonacci") {
    val src = futamuraSource(
      exprDecl,
      listDecl,
      programDecl,
      lookupDecl,
      evalDecl,
      buildFunTableDecl,
      evalProgramDecl,
      fibonacciDecl,
    )("""
      let f = evalProgram[1](fibonacci) in
      f(10)
    """)
    testEvalSurface(src, VNum(55))
  }

  test("the first projection compiles factorial to the expected values") {
    val src = futamuraSource(
      exprDecl,
      listDecl,
      programDecl,
      lookupDecl,
      evalDecl,
      buildFunTableDecl,
      evalProgramDecl,
      factorialDecl,
    )("""
      let f = run(evalProgram[2](factorial)) in
      f(5)
    """)
    testEvalSurface(src, VNum(120))
  }

  test("the first projection compiles fibonacci to the expected values") {
    val src = futamuraSource(
      exprDecl,
      listDecl,
      programDecl,
      lookupDecl,
      evalDecl,
      buildFunTableDecl,
      evalProgramDecl,
      fibonacciDecl,
    )("""
      let f = run(evalProgram[2](fibonacci)) in
      f(10)
    """)
    testEvalSurface(src, VNum(55))
  }

  test("§Futamura: the residual factorial is the recursive function") {
    val expected =
      """|letrec x0 = let x7 (x1) =
         |  let x2 = x1 == 0 in
         |  let x6 = if x2 then
         |    1
         |  else
         |    let x3 = x1 - 1 in
         |    let x4 = x0 x3 in
         |    let x5 = x1 * x4 in x5
         |  in x6
         |in x7
         |in x0""".stripMargin
    val src = futamuraSource(
      exprDecl,
      listDecl,
      programDecl,
      lookupDecl,
      evalDecl,
      buildFunTableDecl,
      evalProgramDecl,
      factorialDecl,
    )("""
      evalProgram[2](factorial)
    """)
    val (value, _) = eval(parse(src))
    assertEquals(instar.pretty.value(value), expected)
  }

  test("§Futamura: the residual fibonacci is the recursive function") {
    val expected =
      """|letrec x0 = let x12 (x1) =
         |  let x2 = x1 == 0 in
         |  let x11 = if x2 then
         |    0
         |  else
         |    let x3 = x1 - 1 in
         |    let x4 = x3 == 0 in
         |    let x10 = if x4 then
         |      1
         |    else
         |      let x5 = x1 - 1 in
         |      let x6 = x0 x5 in
         |      let x7 = x1 - 2 in
         |      let x8 = x0 x7 in
         |      let x9 = x6 + x8 in x9
         |    in x10
         |  in x11
         |in x12
         |in x0""".stripMargin
    val src = futamuraSource(
      exprDecl,
      listDecl,
      programDecl,
      lookupDecl,
      evalDecl,
      buildFunTableDecl,
      evalProgramDecl,
      fibonacciDecl,
    )("""
      evalProgram[2](fibonacci)
    """)
    val (value, _) = eval(parse(src))
    assertEquals(instar.pretty.value(value), expected)
  }
}
