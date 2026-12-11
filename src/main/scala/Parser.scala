package instar.parser

import scala.collection.mutable.ArrayBuffer

import instar.syntax.*
import Expr.*
import Stage.*
import Type.*

object Lexer:
  enum Kind:
    case Identifier
    case IntLit
    case FloatLit
    case LParen
    case RParen
    case LBracket
    case RBracket
    case Colon
    case At
    case Comma
    case Dot
    case Equal
    case Arrow
    case Join
    case FatArrow
    case Plus
    case Minus
    case Star
    case Slash
    case LessEq
    case GreaterEq
    case Less
    case Greater
    case EqEq
    case Bang
    case BangEq
    case True
    case False
    case Fun
    case TFun
    case SFun
    case Lift
    case Let
    case In
    case LetRec
    case Fix
    case If
    case Then
    case Else
    case Ref
    case Alloc
    case Get
    case Set
    case Len
    case ToFloat
    case Assign
    case IsApp
    case Forall
    case Exists
    case Pack
    case Unpack
    case Run
    case Type
    case Match
    case With
    case EOF

  case class Token(kind: Kind, lexeme: String, line: Int, col: Int)

  final class LexerException(message: String) extends RuntimeException(message)

  private val keywords: Map[String, Kind] = Map(
    "true" -> Kind.True,
    "false" -> Kind.False,
    "fun" -> Kind.Fun,
    "tfun" -> Kind.TFun,
    "sfun" -> Kind.SFun,
    "lift" -> Kind.Lift,
    "let" -> Kind.Let,
    "in" -> Kind.In,
    "letrec" -> Kind.LetRec,
    "fix" -> Kind.Fix,
    "if" -> Kind.If,
    "then" -> Kind.Then,
    "else" -> Kind.Else,
    "ref" -> Kind.Ref,
    "alloc" -> Kind.Alloc,
    "get" -> Kind.Get,
    "set" -> Kind.Set,
    "len" -> Kind.Len,
    "toFloat" -> Kind.ToFloat,
    "isApp" -> Kind.IsApp,
    "forall" -> Kind.Forall,
    "exists" -> Kind.Exists,
    "pack" -> Kind.Pack,
    "unpack" -> Kind.Unpack,
    "run" -> Kind.Run,
    "type" -> Kind.Type,
    "match" -> Kind.Match,
    "with" -> Kind.With,
  )

  def lex(input: String): Vector[Token] =
    val out = ArrayBuffer.empty[Token]
    var i = 0
    var line = 1
    var col = 1

    def current(offset: Int = 0): Char =
      input.charAt(i + offset)

    def atEnd(offset: Int = 0): Boolean =
      i + offset >= input.length

    /** Like `current`, but yields NUL past the end, so look-ahead needs no `atEnd` guard. */
    def peek(offset: Int = 0): Char =
      if atEnd(offset) then '\u0000' else current(offset)

    def advance(): Char =
      val ch = input.charAt(i)
      i += 1
      if ch == '\n' then
        line += 1
        col = 1
      else
        col += 1
      ch

    def add(kind: Kind, lexeme: String, startLine: Int, startCol: Int): Unit =
      out += Token(kind, lexeme, startLine, startCol)

    def skipWhitespaceAndComments(): Unit =
      var keepGoing = true
      while keepGoing && !atEnd() do
        current() match
          case ch if ch.isWhitespace =>
            advance()
          case '/' if !atEnd(1) && current(1) == '/' =>
            while !atEnd() && current() != '\n' do advance()
          case '/' if !atEnd(1) && current(1) == '*' =>
            advance()
            advance()
            var closed = false
            while !atEnd() && !closed do
              if current() == '*' && !atEnd(1) && current(1) == '/' then
                advance()
                advance()
                closed = true
              else
                advance()
            if !closed then
              throw LexerException(s"Unterminated block comment at $line:$col")
          case _ =>
            keepGoing = false

    while
      skipWhitespaceAndComments()
      !atEnd()
    do
      val startLine = line
      val startCol = col
      current() match
        case ch if ch.isLetter || ch == '_' =>
          val sb = new StringBuilder
          while !atEnd() && (current().isLetterOrDigit || current() == '_') do
            sb += advance()
          val lexeme = sb.result()
          add(keywords.getOrElse(lexeme, Kind.Identifier), lexeme, startLine, startCol)

        case ch if ch.isDigit =>
          val sb = new StringBuilder
          def takeDigits(): Unit =
            while peek().isDigit do sb += advance()
          takeDigits()
          // `1.5` is a float, but a bare `.` is not part of a number.
          val hasFraction = peek() == '.' && peek(1).isDigit
          if hasFraction then
            sb += advance()
            takeDigits()
          // `1.5E-16` is a float too: `Double.toString` writes them that way.
          val hasExponent = (peek() == 'e' || peek() == 'E') &&
            (peek(1).isDigit || ((peek(1) == '+' || peek(1) == '-') && peek(2).isDigit))
          if hasExponent then
            sb += advance()
            if peek() == '+' || peek() == '-' then sb += advance()
            takeDigits()
          add(if hasFraction || hasExponent then Kind.FloatLit else Kind.IntLit, sb.result(), startLine, startCol)

        case '(' => advance(); add(Kind.LParen, "(", startLine, startCol)
        case ')' => advance(); add(Kind.RParen, ")", startLine, startCol)
        case '[' => advance(); add(Kind.LBracket, "[", startLine, startCol)
        case ']' => advance(); add(Kind.RBracket, "]", startLine, startCol)
        case ':' =>
          advance()
          if !atEnd() && current() == '=' then
            advance()
            add(Kind.Assign, ":=", startLine, startCol)
          else
            add(Kind.Colon, ":", startLine, startCol)
        case '|' => advance(); add(Kind.Join, "|", startLine, startCol)
        case '@' => advance(); add(Kind.At, "@", startLine, startCol)
        case ',' => advance(); add(Kind.Comma, ",", startLine, startCol)
        case '.' => advance(); add(Kind.Dot, ".", startLine, startCol)
        case '+' => advance(); add(Kind.Plus, "+", startLine, startCol)
        case '*' => advance(); add(Kind.Star, "*", startLine, startCol)
        case '/' => advance(); add(Kind.Slash, "/", startLine, startCol)
        case '-' =>
          advance()
          if !atEnd() && current() == '>' then
            advance()
            add(Kind.Arrow, "->", startLine, startCol)
          else
            add(Kind.Minus, "-", startLine, startCol)
        case '=' =>
          advance()
          if !atEnd() && current() == '>' then
            advance()
            add(Kind.FatArrow, "=>", startLine, startCol)
          else if !atEnd() && current() == '=' then
            advance()
            add(Kind.EqEq, "==", startLine, startCol)
          else
            add(Kind.Equal, "=", startLine, startCol)
        case '!' =>
          advance()
          if !atEnd() && current() == '=' then
            advance()
            add(Kind.BangEq, "!=", startLine, startCol)
          else
            add(Kind.Bang, "!", startLine, startCol)
        case '<' =>
          advance()
          if !atEnd() && current() == '=' then
            advance()
            add(Kind.LessEq, "<=", startLine, startCol)
          else
            add(Kind.Less, "<", startLine, startCol)
        case '>' =>
          advance()
          if !atEnd() && current() == '=' then
            advance()
            add(Kind.GreaterEq, ">=", startLine, startCol)
          else
            add(Kind.Greater, ">", startLine, startCol)
        case other =>
          throw LexerException(s"Unexpected character $other at $startLine:$startCol")

    out += Token(Kind.EOF, "", line, col)
    out.toVector

import Lexer.Kind
import Lexer.Token

final class ParserException(message: String) extends RuntimeException(message)

def lex(input: String): Vector[Token] =
  Lexer.lex(input)

def parse(input: String): Expr =
  Parser(lex(input)).parseProgram()

def parseType(input: String): Type =
  Parser(lex(input)).parseStandaloneType()

private case class Parser(tokens: Vector[Token]):
  private enum HeaderBinder:
    case Stage(name: String, constraints: List[StageConstraint])
    case TypeParam(name: String)
    case Term(name: String, ty: Type)

  private var pos = 0
  private var typeScope: List[String] = Nil

  private def isDataType(name: String): Boolean = typeScope.contains(name)

  private def current: Token = tokens(pos)
  private def peek(offset: Int): Token = tokens(math.min(pos + offset, tokens.length - 1))
  private def at(kind: Kind): Boolean = current.kind == kind
  private def advance(): Token =
    val tok = current
    if pos < tokens.length - 1 then pos += 1
    tok

  private def expect(kind: Kind, expected: String): Token =
    if at(kind) then advance()
    else fail(s"Expected $expected but found `${current.lexeme}`")

  private def fail(message: String): Nothing =
    throw ParserException(s"$message at ${current.line}:${current.col}")

  def parseProgram(): Expr =
    val expr = parseExpr()
    expect(Kind.EOF, "end of input")
    expr

  def parseStandaloneType(): Type =
    val ty = parseTypeExpr()
    expect(Kind.EOF, "end of input")
    ty

  private def parseExpr(): Expr =
    current.kind match
      case Kind.Let => parseLet()
      case Kind.LetRec => parseLetRec()
      case Kind.Fun => parseFun()
      case Kind.TFun => parseTFun()
      case Kind.SFun => parseSFun()
      case Kind.Fix => parseFix()
      case Kind.If => parseIf()
      case Kind.Type => parseTypeDecl()
      case Kind.Match => parseMatch()
      case Kind.Pack => parsePack()
      case Kind.Unpack => parseUnpack()
      case _ => parseAssignment()

  private def parseAssignment(): Expr =
    val lhs = parseComparison()
    if at(Kind.Assign) then
      advance()
      val stage = parseOptionalStageValue()
      val rhs = parseAssignment()
      EAssign(lhs, rhs, stage)
    else
      lhs

  private def parseLet(): Expr =
    expect(Kind.Let, "`let`")
    val name = parseVarBinder("binding name")
    val binders = parseHeaderBinders()

    if binders.nonEmpty then
      val retTy = parseOptionalTypeAnnotation()
      expect(Kind.Equal, "`=`")
      val rhsBody = parseExpr()
      expect(Kind.In, "`in`")
      val body = parseExpr()

      val rhs = buildHeaderRhs(binders, retTy, rhsBody)
      ELet(name, rhs, body)
    else
      val ann = parseOptionalTypeAnnotation()
      expect(Kind.Equal, "`=`")
      val rhs = parseExpr()
      expect(Kind.In, "`in`")
      val body = parseExpr()
      ann match
        case Some(ty) => ELet(name, EAscribe(rhs, ty), body)
        case None => ELet(name, rhs, body)

  private def parseLetRec(): Expr =
    expect(Kind.LetRec, "`letrec`")
    val stage = parseOptionalStageValue()
    val name = parseVarBinder("recursive binding name")
    val binders = parseHeaderBinders()

    if binders.nonEmpty then
      val retTy = parseOptionalTypeAnnotation()
      expect(Kind.Equal, "`=`")
      val rhsBody = parseExpr()
      expect(Kind.In, "`in`")
      val body = parseExpr()

      val rhs = buildHeaderRhs(binders, retTy, rhsBody)
      val rhsWithAnn =
        retTy match
          case Some(ty) => EAscribe(rhs, buildHeaderType(binders, ty))
          case None => rhs // Note: this is the case letrec defines a function without explicitly annotating the result type.
      ELetRec(name, rhsWithAnn, body, stage)
    else
      val ann = parseOptionalTypeAnnotation()
      expect(Kind.Equal, "`=`")
      val rhs = parseExpr()
      expect(Kind.In, "`in`")
      val body = parseExpr()
      ann match
        case Some(ty) => ELetRec(name, EAscribe(rhs, ty), body, stage)
        case None => ELetRec(name, rhs, body, stage)

  private def parseFun(): Expr =
    expect(Kind.Fun, "`fun`")
    val stage = parseOptionalStageValue()
    expect(Kind.LParen, "`(`")
    val arg = parseVarBinder("parameter name")
    expect(Kind.Colon, "`:` after function parameter")
    val argTy = parseTypeExpr()
    expect(Kind.RParen, "`)`")
    val retTy = parseOptionalTypeAnnotation()
    expect(Kind.FatArrow, "`=>`")
    val lam = ELam(arg, Some(argTy), parseExpr(), retTy)
    stage match
      case None | Some(Sta) => lam
      case Some(st) => ELift(lam, st)

  private def parseSFun(): Expr =
    expect(Kind.SFun, "`sfun`")
    val binders = parseStageBinders()
    binders.foreach { case (name, _) =>
      if !isLowerName(name) then fail(s"Stage variables must be lowercase; found `$name`")
    }
    val ann = parseOptionalTypeAnnotation()
    expect(Kind.FatArrow, "`=>`")
    val lam = binders.foldRight(parseExpr()) { case ((st, constraints), body) =>
      ESLam(st, body, constraints)
    }
    ann.foreach(t => lam.withType(t))
    lam

  private def parseTFun(): Expr =
    expect(Kind.TFun, "`tfun`")
    val names = parseBracketNames("type variable").map { name =>
      if isUpperName(name) then name
      else fail(s"Type variables must be uppercase; found `$name`")
    }
    expect(Kind.FatArrow, "`=>`")
    names.foldRight(parseExpr())((name, acc) => ETLam(name, acc))

  private def parseFix(): Expr =
    expect(Kind.Fix, "`fix`")
    val stage = parseOptionalStageValue()
    val name = parseVarBinder("fixpoint name")
    val ann = parseOptionalTypeAnnotation()
    expect(Kind.Dot, "`.`")
    val body = parseExpr()
    val rhs = ann match
      case Some(ty) => EAscribe(body, ty)
      case None => body
    ELetRec(name, rhs, EVar(name), stage)

  private def parseIf(): Expr =
    expect(Kind.If, "`if`")
    val stage = parseOptionalStageValue()
    val cond = parseExpr()
    expect(Kind.Then, "`then`")
    val thn = parseExpr()
    expect(Kind.Else, "`else`")
    val els = parseExpr()
    ECond(cond, thn, els, stage)

  private def parseTypeDecl(): Expr =
    expect(Kind.Type, "`type`")
    val name = parseIdentifier("type name")
    if !isUpperName(name) then fail(s"Type names must be uppercase; found `$name`")
    val params = ArrayBuffer.empty[String]
    while at(Kind.LBracket) do
      parseBracketNames("type or stage parameter").foreach(params += _)
    expect(Kind.Equal, "`=`")
    typeScope = name :: typeScope // recursive: its own fields may mention it
    val ctors = parseConstructors()
    expect(Kind.In, "`in`")
    val body = parseExpr()
    typeScope = typeScope.tail
    ETypeDecl(name, params.toList, ctors, body)

  private def parseConstructors(): List[Constructor] =
    val ctors = ArrayBuffer.empty[Constructor]
    ctors += parseConstructor()
    while at(Kind.Join) do
      advance()
      ctors += parseConstructor()
    ctors.toList

  private def parseConstructor(): Constructor =
    val name = parseIdentifier("constructor name")
    if !isUpperName(name) then fail(s"Constructor names must be uppercase; found `$name`")
    if !at(Kind.LParen) then Constructor(name, Nil)
    else
      advance()
      val fieldTypes = ArrayBuffer.empty[Type]
      if !at(Kind.RParen) then
        fieldTypes += parseTypeExpr()
        while at(Kind.Comma) do
          advance()
          fieldTypes += parseTypeExpr()
      expect(Kind.RParen, "`)`")
      Constructor(name, fieldTypes.toList)

  private def parseMatch(): Expr =
    expect(Kind.Match, "`match`")
    val scrutinee = parseExpr()
    expect(Kind.With, "`with`")
    val cases = ArrayBuffer.empty[MatchCase]
    while at(Kind.Join) do
      advance()
      cases += parseMatchCase()
    if cases.isEmpty then fail("Expected at least one `|` case")
    EMatch(scrutinee, cases.toList)

  private def parseMatchCase(): MatchCase =
    val con = parseIdentifier("constructor name in pattern")
    if !isUpperName(con) then fail(s"Pattern heads must be constructors (uppercase); found `$con`")
    val binders =
      if at(Kind.LParen) then
        advance()
        val names = ArrayBuffer.empty[String]
        if !at(Kind.RParen) then
          names += parseVarBinder("pattern binder")
          while at(Kind.Comma) do
            advance()
            names += parseVarBinder("pattern binder")
        expect(Kind.RParen, "`)`")
        names.toList
      else Nil
    expect(Kind.FatArrow, "`=>`")
    MatchCase(con, binders, parseExpr())

  private def parsePack(): Expr =
    expect(Kind.Pack, "`pack`")
    expect(Kind.LBracket, "`[`")
    val witness = parseTypeExpr()
    expect(Kind.Comma, "`,` between witness type and payload")
    val payload = parseExpr()
    expect(Kind.RBracket, "`]`")
    EPack(witness, payload)

  private def parseUnpack(): Expr =
    expect(Kind.Unpack, "`unpack`")
    expect(Kind.LBracket, "`[`")
    val typeVar = parseIdentifier("type variable")
    if !isUpperName(typeVar) then fail(s"Existential type variables must be uppercase; found `$typeVar`")
    expect(Kind.Comma, "`,` between type variable and binder")
    val x = parseVarBinder("binding name")
    expect(Kind.RBracket, "`]`")
    expect(Kind.Equal, "`=`")
    val packed = parseExpr()
    expect(Kind.In, "`in`")
    val body = parseExpr()
    EUnpack(typeVar, x, packed, body)

  private def parseComparison(): Expr =
    var expr = parseAdditive()
    while
      current.kind match
        case Kind.LessEq | Kind.GreaterEq | Kind.Less | Kind.Greater | Kind.EqEq | Kind.BangEq => true
        case _ => false
    do
      val op = advance().lexeme
      val stage = parseOptionalStageValue()
      val rhs = parseAdditive()
      expr = EBinOp(op, expr, rhs, stage)
    expr

  private def parseAdditive(): Expr =
    var expr = parseMultiplicative()
    while at(Kind.Plus) || at(Kind.Minus) do
      val op = advance().lexeme
      val stage = parseOptionalStageValue()
      val rhs = parseMultiplicative()
      expr = EBinOp(op, expr, rhs, stage)
    expr

  private def parseMultiplicative(): Expr =
    var expr = parseUnary()
    while at(Kind.Star) || at(Kind.Slash) do
      val op = advance().lexeme
      val stage = parseOptionalStageValue()
      val rhs = parseUnary()
      expr = EBinOp(op, expr, rhs, stage)
    expr

  private def parseUnary(): Expr =
    if at(Kind.Minus) then
      advance()
      val stage = parseOptionalStageValue()
      if stage.isEmpty && at(Kind.IntLit) then ENum(-advance().lexeme.toInt)
      else if stage.isEmpty && at(Kind.FloatLit) then EFloat(-advance().lexeme.toDouble)
      else EUnaryOp("-", parseUnary(), stage)
    else if at(Kind.Bang) then
      advance()
      val stage = parseOptionalStageValue()
      EDeref(parseUnary(), stage)
    else
      parseApplication()

  private def parseApplication(): Expr =
    var expr = parseAtomicPostfix()
    var keepGoing = true
    while keepGoing do
      current.kind match
        case Kind.LBracket =>
          expr = parseBracketArgs().foldLeft(expr) {
            case (e, st: Stage) => ESApp(e, st)
            case (e, ty: Type) => ETApp(e, ty)
          }
        case Kind.LParen =>
          advance()
          val arg = parseExpr()
          expect(Kind.RParen, "`)`")
          expr = EApp(expr, arg, parseOptionalStageValue())
        case kind if canStartJuxtapositionArg(kind) =>
          val arg = parseJuxtapositionArg()
          expr = EApp(expr, arg, parseOptionalStageValue())
        case _ =>
          keepGoing = false
    expr

  private def parseAtomicPostfix(): Expr =
    def loop(expr: Expr): Expr =
      current.kind match
        case Kind.LBracket =>
          loop(parseBracketArgs().foldLeft(expr) {
            case (e, st: Stage) => ESApp(e, st)
            case (e, ty: Type) => ETApp(e, ty)
          })
        case _ => expr
    loop(parsePrimary())

  private def parseJuxtapositionArg(): Expr =
    parseAtomicPostfix()

  private def canStartJuxtapositionArg(kind: Kind): Boolean =
    kind match
      case Kind.IntLit | Kind.FloatLit | Kind.True | Kind.False | Kind.Identifier | Kind.Lift | Kind.Ref | Kind.IsApp | Kind.Run |
          Kind.Alloc | Kind.Get | Kind.Set | Kind.Len | Kind.ToFloat =>
        true
      case _ => false

  private def parsePrimary(): Expr =
    current.kind match
      case Kind.IntLit =>
        ENum(advance().lexeme.toInt)
      case Kind.FloatLit =>
        EFloat(advance().lexeme.toDouble)
      case Kind.True =>
        advance()
        EBool(true)
      case Kind.False =>
        advance()
        EBool(false)
      case Kind.Identifier =>
        if isUpperName(current.lexeme) then parseConstructorApp()
        else EVar(advance().lexeme)
      case Kind.Lift =>
        parseLift()
      case Kind.Ref =>
        parseRef()
      case Kind.Alloc | Kind.Get | Kind.Set | Kind.Len =>
        parseArrayOp()
      case Kind.ToFloat =>
        parseFloatConversion()
      case Kind.IsApp =>
        parseIsApp()
      case Kind.Run =>
        parseRun()
      case Kind.LParen =>
        parseParenExpr()
      case _ =>
        fail(s"Unexpected token `${current.lexeme}`")

  private def parseConstructorApp(): Expr =
    val name = advance().lexeme
    val typeArgs = if at(Kind.LBracket) then parseBracketArgs() else Nil
    if !at(Kind.LParen) then ECon(name, typeArgs, Nil)
    else
      advance()
      val args = ArrayBuffer.empty[Expr]
      if !at(Kind.RParen) then
        args += parseExpr()
        while at(Kind.Comma) do
          advance()
          args += parseExpr()
      expect(Kind.RParen, "`)`")
      ECon(name, typeArgs, args.toList)

  private def parseLift(): Expr =
    expect(Kind.Lift, "`lift`")
    val stage = parseBracketStage()
    expect(Kind.LParen, "`(`")
    val expr = parseExpr()
    expect(Kind.RParen, "`)`")
    ELift(expr, stage)

  private def parseRef(): Expr =
    expect(Kind.Ref, "`ref`")
    val stage = parseOptionalStageValue()
    expect(Kind.LParen, "`(`")
    val expr = parseExpr()
    expect(Kind.RParen, "`)`")
    EAlloc(expr, stage)

  private def parseArrayOp(): Expr =
    val op = advance()
    val stage = parseOptionalStageValue()
    expect(Kind.LParen, "`(`")
    val args = ArrayBuffer.empty[Expr]
    if !at(Kind.RParen) then
      args += parseExpr()
      while at(Kind.Comma) do
        advance()
        args += parseExpr()
    expect(Kind.RParen, "`)`")
    (op.kind, args.toList) match
      case (Kind.Alloc, List(n, init)) => EArrAlloc(n, init, stage)
      case (Kind.Get, List(a, i)) => EArrGet(a, i, stage)
      case (Kind.Set, List(a, i, v)) => EArrSet(a, i, v, stage)
      case (Kind.Len, List(a)) => EArrLen(a, stage)
      case _ => fail(s"malformed array operation `${op.lexeme}`")

  private def parseFloatConversion(): Expr =
    expect(Kind.ToFloat, "`toFloat`")
    val stage = parseOptionalStageValue()
    expect(Kind.LParen, "`(`")
    val expr = parseExpr()
    expect(Kind.RParen, "`)`")
    EUnaryOp("toFloat", expr, stage)

  private def parseIsApp(): Expr =
    expect(Kind.IsApp, "`isApp`")
    expect(Kind.LParen, "`(`")
    val expr = parseExpr()
    expect(Kind.RParen, "`)`")
    EIsApp(expr)

  private def parseRun(): Expr =
    expect(Kind.Run, "`run`")
    expect(Kind.LParen, "`(`")
    val expr = parseExpr()
    expect(Kind.RParen, "`)`")
    ERun(expr)

  private def parseParenExpr(): Expr =
    expect(Kind.LParen, "`(`")
    if at(Kind.RParen) then
      advance()
      EUnit
    else
      val expr = parseExpr()
      if at(Kind.Colon) then
        advance()
        val ty = parseTypeExpr()
        expect(Kind.RParen, "`)`")
        EAscribe(expr, ty)
      else
        expect(Kind.RParen, "`)`")
        expr

  private def parseTypeExpr(): Type =
    current.kind match
      case Kind.Forall =>
        advance()
        val binders = parseStageBinders()
        val effect = if at(Kind.FatArrow) then
          advance()
          parseBracketStage(allowJoin = true)
        else
          expect(Kind.Dot, "`.`")
          Pure
        binders.zipWithIndex.foldRight(parseTypeExpr()) { case (((name, constraints), i), body) =>
          val latent = if i == binders.size - 1 then effect else Pure
          if isLowerName(name) then TForallSt(name, body, constraints, latent).at()
          else if constraints.isEmpty then TForallTy(name, body, latent)
          else fail("Type binders cannot have stage constraints")
        }
      case Kind.Exists =>
        advance()
        val names = parseBracketNames("type variable")
        names.foreach { name =>
          if !isUpperName(name) then fail(s"Existential type variables must be uppercase; found `$name`")
        }
        expect(Kind.Dot, "`.`")
        names.foldRight(parseTypeExpr())((name, acc) => TExistsTy(name, acc))
      case _ =>
        parseArrowType()

  private def parseArrowType(): Type =
    val lhs = parseAtType()
    if at(Kind.Arrow) then
      advance()
      val effect = if at(Kind.LBracket) then parseBracketStage(allowJoin = true) else Pure
      TFun(lhs, parseTypeExpr(), effect).at()
    else lhs

  private def parseAtType(): Type =
    val base = parseAtomicType()
    if at(Kind.At) then
      advance()
      val stage = parseStage(allowJoin = false)
      TAt(base.base, stage)
    else base

  private def parseAtomicType(): Type =
    current.kind match
      case Kind.Identifier =>
        val name = advance().lexeme
        val args = if at(Kind.LBracket) then parseBracketArgs() else Nil
        if isDataType(name) then TCon(name, args).at() else applyTypeConstructor(name, args).at()
      case Kind.LParen =>
        advance()
        val ty = parseTypeExpr()
        expect(Kind.RParen, "`)`")
        ty
      case _ => fail("Expected a type")

  private def applyTypeConstructor(name: String, args: List[Stage | Type]): Type =
    (name, args) match
      case ("Unit", Nil) => TUnit
      case ("Int", Nil) => TInt
      case ("Bool", Nil) => TBool
      case ("Float", Nil) => TFloat
      case ("Ref", List(t: Type)) => TRef(t)
      case ("Array", List(t: Type)) => TArr(t)
      case ("Array", _) =>
        fail("`Array` takes exactly one type argument: `Array[T]`")
      case ("Code", List(t: Type)) => normalizeType(t)
      case ("Code", _) =>
        fail("`Code` takes exactly one type argument: `Code[T]`")
      case ("Ref", _) =>
        fail("`Ref` takes exactly one type argument: `Ref[T]`")
      case (v, Nil) if isUpperName(v) => TVar(v)
      case (v, Nil) =>
        fail(s"Type variables must be uppercase; found `$v`")
      case (v, _) =>
        fail(s"Unsupported type constructor `$v`")

  private def normalizeType(ty: Type): Type =
    val base = ty.base match
      case TFun(arg, ret, _) => TFun(normalizeType(arg), normalizeType(ret))
      case TRef(inner) => TRef(normalizeType(inner))
      case TArr(inner) => TArr(normalizeType(inner))
      case TForallTy(typeVar, body, _) => TForallTy(typeVar, normalizeType(body))
      case TExistsTy(typeVar, body) => TExistsTy(typeVar, normalizeType(body))
      case TCon(name, args) => TCon(name, args.map {
        case t: Type => normalizeType(t)
        case _: Stage => Dyn
      })
      case TForallSt(s, body, constraints, eff) => TForallSt(s, normalizeType(body), constraints, eff)
      case other => other
    base.at(Dyn)

  private def parseOptionalTypeAnnotation(): Option[Type] =
    if at(Kind.Colon) then
      advance()
      Some(parseTypeExpr())
    else
      None

  private def parseHeaderBinders(): List[HeaderBinder] =
    val out = ArrayBuffer.empty[HeaderBinder]
    var keepGoing = true
    while keepGoing do
      current.kind match
        case Kind.LBracket =>
          parseStageBinders().foreach { case (name, constraints) =>
            if isLowerName(name) then out += HeaderBinder.Stage(name, constraints)
            else if constraints.isEmpty then out += HeaderBinder.TypeParam(name)
            else fail("Type binders cannot have stage constraints")
          }
        case Kind.LParen =>
          advance()
          val arg = parseVarBinder("parameter name")
          expect(Kind.Colon, "`:` after function parameter")
          val argTy = parseTypeExpr()
          expect(Kind.RParen, "`)`")
          out += HeaderBinder.Term(arg, argTy)
        case _ =>
          keepGoing = false
    out.toList

  private def buildHeaderRhs(binders: List[HeaderBinder], retTy: Option[Type], body: Expr): Expr =
    var pendingRet = retTy
    binders.foldRight(body) {
      case (HeaderBinder.Stage(name, constraints), acc) =>
        ESLam(name, acc, constraints)
      case (HeaderBinder.TypeParam(name), acc) =>
        ETLam(name, acc)
      case (HeaderBinder.Term(name, ty), acc) =>
        val lam = ELam(name, Some(ty), acc, pendingRet)
        pendingRet = None
        lam
    }

  private def buildHeaderType(binders: List[HeaderBinder], retTy: Type): Type =
    binders.foldRight(retTy) {
      case (HeaderBinder.Stage(name, constraints), acc) => TForallSt(name, acc, constraints)
      case (HeaderBinder.TypeParam(name), acc) => TForallTy(name, acc)
      case (HeaderBinder.Term(_, ty), acc) => TFun(ty, acc)
    }

  private def parseStage(allowJoin: Boolean = false): Stage =
    def atom(): Stage = current.kind match
      case Kind.IntLit =>
        val n = advance().lexeme.toInt
        if n != 1 && n != 2 then fail("Stage indices must be 1 or 2")
        SNum(n)
      case Kind.Identifier if allowJoin && current.lexeme == "case" && peek(1).kind == Kind.LParen =>
        advance()
        advance()
        val cond = parseStage()
        expect(Kind.Comma, "`,`")
        val static = parseStage(allowJoin = true)
        expect(Kind.Comma, "`,`")
        val dynamic = parseStage(allowJoin = true)
        expect(Kind.RParen, "`)`")
        scase(cond, static, dynamic)
      case Kind.Identifier =>
        val name = parseIdentifier("stage variable")
        if isLowerName(name) then SVar(name)
        else fail(s"Stage variables must be lowercase; found `$name`")
      case Kind.LParen =>
        advance()
        val stage = parseStage(allowJoin)
        expect(Kind.RParen, "`)` after stage expression")
        stage
      case _ => fail("Expected a stage")
    var stage = atom()
    while allowJoin && at(Kind.Join) &&
        !(peek(1).kind == Kind.Identifier && isUpperName(peek(1).lexeme)) do
      advance()
      stage = stage | atom()
    stage

  private def parseStageBinders(): List[(String, List[StageConstraint])] =
    expect(Kind.LBracket, "`[`")
    val names = ArrayBuffer(parseBinderName("stage or type variable"))
    while at(Kind.Comma) do
      advance()
      names += parseBinderName("stage or type variable")
    val constraints = ArrayBuffer.empty[StageConstraint]
    if at(Kind.Colon) then
      advance()
      def constraint(): StageConstraint =
        val lower = parseStage()
        expect(Kind.LessEq, "`<=` in a stage constraint")
        StageConstraint(lower, parseStage())
      constraints += constraint()
      while at(Kind.Comma) do
        advance()
        constraints += constraint()
    expect(Kind.RBracket, "`]`")
    names.toList.init.map(_ -> Nil) :+ (names.last -> constraints.toList)

  private def parseOptionalStageValue(): Option[Stage] =
    if at(Kind.At) then
      advance()
      val stage = parseStage(allowJoin = false)
      Some(stage)
    else
      None

  private def parseBracketStage(allowJoin: Boolean = false): Stage =
    expect(Kind.LBracket, "`[`")
    val st = parseStage(allowJoin)
    expect(Kind.RBracket, "`]`")
    st

  private def parseBracketNames(expected: String): List[String] =
    expect(Kind.LBracket, "`[`")
    val names = ArrayBuffer.empty[String]
    names += parseBinderName(expected)
    while at(Kind.Comma) do
      advance()
      names += parseBinderName(expected)
    expect(Kind.RBracket, "`]`")
    names.toList

  private def parseBinderName(expected: String): String =
    val name = parseIdentifier(expected)
    if isLowerName(name) || isUpperName(name) then name
    else fail(s"Expected a lowercase stage variable or an uppercase type variable but found `$name`")

  private def parseVarBinder(expected: String): String =
    val name = parseIdentifier(expected)
    if name == "_" || isLowerName(name) then name
    else fail(s"Expected $expected (lowercase or `_`) but found `$name`")

  private def parseBracketArgs(): List[Stage | Type] =
    expect(Kind.LBracket, "`[`")
    val args = ArrayBuffer.empty[Stage | Type]
    args += parseBracketArg()
    while at(Kind.Comma) do
      advance()
      args += parseBracketArg()
    expect(Kind.RBracket, "`]`")
    args.toList

  private def parseBracketArg(): Stage | Type =
    current.kind match
      case Kind.IntLit => parseStage()
      case Kind.Identifier if isLowerName(current.lexeme) => parseStage()
      case Kind.Identifier if isUpperName(current.lexeme) => parseTypeExpr()
      case Kind.LParen =>
        var offset = 1
        while peek(offset).kind == Kind.LParen do offset += 1
        val next = peek(offset)
        if next.kind == Kind.IntLit ||
            (next.kind == Kind.Identifier && isLowerName(next.lexeme)) then parseStage()
        else parseTypeExpr()
      case Kind.Forall | Kind.Exists => parseTypeExpr()
      case _ =>
        fail(s"Expected a stage variable (lowercase) or a type (uppercase) but found `${current.lexeme}`")

  private def isLowerName(name: String): Boolean =
    name.headOption.exists(_.isLower)

  private def isUpperName(name: String): Boolean =
    name.headOption.exists(_.isUpper)

  private def parseIdentifier(expected: String): String =
    if at(Kind.Identifier) then advance().lexeme
    else fail(s"Expected $expected")
