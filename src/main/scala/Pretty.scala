package instar.pretty

import scala.collection.mutable.ArrayBuffer

import instar.interp.Value
import instar.interp.Value.*
import instar.syntax.*
import Expr.*
import Stage.*
import Type.*

private enum HeaderBinder:
  case Stage(name: String, constraints: List[StageConstraint])
  case TypeParam(name: String)
  case Term(name: String, ty: Option[Type])

def expr(expr: Expr): String =
  renderExpr(expr, 0)

def value(value: Value): String =
  value match
    case VCode(t) => renderPretty(t, 0)
    case VCon(tag, fields) =>
      if fields.isEmpty then tag else fields.map(instar.pretty.value).mkString(s"$tag(", ", ", ")")
    case VUnit => "()"
    case VNum(i) => i.toString
    case VFloat(d) => d.toString
    case VBool(b) => b.toString
    case VLoc(loc) => s"loc($loc)"
    case VSClo(st, _, _, _) => s"<stage-closure:$st>"
    case VTClo(_, _, _) => "<type-closure>"
    case VPack(_) => "<existential-package>"
    case VClo(x, _, _, _, _, _) => s"<closure:$x>"
    case VBNClo(x, _, _, _, _, _) => s"<cbn-closure:$x>"
    case VThunk(_, _, _) => "<thunk>"

private def pad(indent: Int): String = "  " * indent

/** Multi-line rendering used for generated code; `expr` stays the compact
  * canonical form used for round-trips.
  */
private def renderPretty(expr: Expr, indent: Int): String =
  expr match
    case ELet(x, rhs, body) =>
      renderPrettyLet(s"let $x", rhs, body, indent)
    case ELetRec(f, rhs, body, st) =>
      renderPrettyLet(s"letrec${renderStageValue(st)} $f", rhs, body, indent)
    case ECond(c, t, e, st) =>
      s"if${renderStageValue(st)} ${renderExpr(c, 0)} then\n" +
        s"${pad(indent + 1)}${renderPretty(t, indent + 1)}\n" +
        s"${pad(indent)}else\n" +
        s"${pad(indent + 1)}${renderPretty(e, indent + 1)}"
    case _ => renderExpr(expr, 0)

private def renderPrettyLet(head: String, rhs: Expr, body: Expr, indent: Int): String =
  extractHeader(rhs) match
    case Some((binders, retTy, coreBody)) =>
      val header = s"$head${renderHeader(binders)}${renderReturn(retTy)} ="
      s"$header\n${pad(indent + 1)}${renderPretty(coreBody, indent + 1)}" +
        s"\n${pad(indent)}in${renderPrettyBody(body, indent)}"
    case None =>
      val rhsIsMultiline = isMultilineExpr(rhs)
      val rhsText =
        if rhsIsMultiline then s" ${renderPretty(rhs, indent)}"
        else s" ${renderExpr(rhs, 0)}"
      val inText = if rhsIsMultiline then s"\n${pad(indent)}in" else " in"
      s"$head =$rhsText$inText${renderPrettyBody(body, indent)}"

private def renderPrettyBody(body: Expr, indent: Int): String =
  if isLetExpr(body) then s"\n${pad(indent)}${renderPretty(body, indent)}"
  else s" ${renderExpr(body, 0)}"

private def isLetExpr(expr: Expr): Boolean =
  expr match
    case ELet(_, _, _) | ELetRec(_, _, _, _) => true
    case _ => false

private def isMultilineExpr(expr: Expr): Boolean =
  expr match
    case ELet(_, _, _) | ELetRec(_, _, _, _) | ECond(_, _, _, _) => true
    case _ => false

private def renderExpr(expr: Expr, parentPrec: Int): String =
  expr match
    case ELet(x, rhs, body) =>
      val rendered = extractHeader(rhs) match
        case Some((binders, retTy, coreBody)) =>
          s"let $x${renderHeader(binders)}${renderReturn(retTy)} = ${renderExpr(coreBody, 0)} in ${renderExpr(body, 0)}"
        case None =>
          s"let $x = ${renderExpr(rhs, 0)} in ${renderExpr(body, 0)}"
      maybeParens(rendered, parentPrec > 0)

    case ELetRec(f, rhs, body, st) =>
      val header = rhs match
        case EAscribe(_, _) => None
        case _ => extractHeader(rhs)
      val rendered = header match
        case Some((binders, retTy, coreBody)) =>
          s"letrec${renderStageValue(st)} $f${renderHeader(binders)}${renderReturn(retTy)} = ${renderExpr(coreBody, 0)} in ${renderExpr(body, 0)}"
        case None =>
          s"letrec${renderStageValue(st)} $f = ${renderExpr(rhs, 0)} in ${renderExpr(body, 0)}"
      maybeParens(rendered, parentPrec > 0)

    case ECond(e1, e2, e3, st) =>
      maybeParens(
        s"if${renderStageValue(st)} ${renderExpr(e1, 0)} then ${renderExpr(e2, 0)} else ${renderExpr(e3, 0)}",
        parentPrec > 0,
      )

    case ELam(x, argTy, body, retTy) =>
      val arg = argTy.map(t => s": ${renderType(t, 0)}").getOrElse("")
      maybeParens(
        s"fun($x$arg)${renderReturn(retTy)} => ${renderExpr(body, 0)}",
        parentPrec > 0,
      )

    case EBNLam(x, argTy, body, retTy) =>
      val arg = argTy.map(t => s": ${renderType(t, 0)}").getOrElse("")
      maybeParens(
        s"fun!($x$arg)${renderReturn(retTy)} => ${renderExpr(body, 0)}",
        parentPrec > 0,
      )

    case ESLam(_, _, _) =>
      val (base, stages) = collectStageLambdas(expr)
      val rendered =
        if stages.forall(_._2.isEmpty) then
          s"sfun[${stages.map(_._1).mkString(", ")}] => ${renderExpr(base, 0)}"
        else stages.foldRight(renderExpr(base, 0)) { case ((name, constraints), body) =>
          s"sfun[$name${renderConstraints(constraints)}] => $body"
        }
      maybeParens(
        rendered,
        parentPrec > 0,
      )

    case ESApp(_, _) | ETApp(_, _) =>
      val (base, args) = collectBracketApps(expr)
      val rendered = args
        .map {
          case st: Stage => renderStage(st)
          case ty: Type => renderType(ty, 0)
        }
        .mkString(", ")
      maybeParens(s"${renderExpr(base, 9)}[$rendered]", parentPrec > 8)

    case ETLam(_, _) =>
      val (base, tyVars) = collectTypeLambdas(expr)
      maybeParens(
        s"tfun[${tyVars.mkString(", ")}] => ${renderExpr(base, 0)}",
        parentPrec > 0,
      )

    case EPack(witness, e) =>
      maybeParens(
        s"pack [${renderType(witness, 0)}, ${renderExpr(e, 0)}]",
        parentPrec > 0,
      )

    case EUnpack(typeVar, x, packed, body) =>
      maybeParens(
        s"unpack [$typeVar, $x] = ${renderExpr(packed, 0)} in ${renderExpr(body, 0)}",
        parentPrec > 0,
      )

    case ELift(lam @ ELam(_, _, _, _), st) if st != Sta =>
      renderLiftedFun(lam, st, parentPrec)

    case ELift(e, st) =>
      maybeParens(
        s"lift[${renderStage(st)}](${renderExpr(e, 0)})",
        parentPrec > 7,
      )

    case ERun(t) =>
      maybeParens(s"run(${renderExpr(t, 0)})", parentPrec > 7)

    case EApp(e1, e2, st) =>
      val rendered = s"${renderExpr(e1, 8)} ${renderAppArg(e2)}${renderStageValue(st)}"
      maybeParens(rendered, parentPrec > 8)

    case ECBNApp(e1, e2) =>
      val rendered = s"${renderExpr(e1, 8)}(${renderExpr(e2, 0)})"
      maybeParens(rendered, parentPrec > 7)

    case EAssign(e1, e2, st) =>
      maybeParens(
        s"${renderExpr(e1, 1)} :=${renderStageValue(st)} ${renderExpr(e2, 1)}",
        parentPrec > 1,
      )

    case EBinOp(op, e1, e2, st) =>
      val prec = opPrecedence(op)
      maybeParens(
        s"${renderExpr(e1, prec)} ${renderOp(op, st)} ${renderExpr(e2, prec + 1)}",
        parentPrec > prec,
      )

    case EUnaryOp("toFloat", e, st) =>
      s"toFloat${renderStageValue(st)}(${renderExpr(e, 0)})"

    case EUnaryOp(op, e, st) =>
      maybeParens(s"$op${renderStageValue(st)} ${renderExpr(e, 6)}", parentPrec > 6)

    case EAlloc(e, st) =>
      maybeParens(s"ref${renderStageValue(st)}(${renderExpr(e, 0)})", parentPrec > 7)

    case EDeref(e, st) =>
      maybeParens(s"!${renderStageValue(st)} ${renderExpr(e, 6)}", parentPrec > 6)

    case EArrAlloc(n, init, st) =>
      s"alloc${renderStageValue(st)}(${renderExpr(n, 0)}, ${renderExpr(init, 0)})"

    case EArrGet(a, i, st) =>
      s"get${renderStageValue(st)}(${renderExpr(a, 0)}, ${renderExpr(i, 0)})"

    case EArrSet(a, i, v, st) =>
      s"set${renderStageValue(st)}(${renderExpr(a, 0)}, ${renderExpr(i, 0)}, ${renderExpr(v, 0)})"

    case EArrLen(a, st) =>
      s"len${renderStageValue(st)}(${renderExpr(a, 0)})"


    case EAscribe(e, asTy) =>
      maybeParens(s"${renderExpr(e, 0)} : ${renderType(asTy, 0)}", true)

    case ETypeDecl(name, params, ctors, body) =>
      val binders = if params.isEmpty then "" else params.mkString("[", ", ", "]")
      val constructors = ctors.map { c =>
        c.name + (if c.fieldTypes.isEmpty then "" else c.fieldTypes.map(renderType(_, 0)).mkString("(", ", ", ")"))
      }.mkString(" | ")
      maybeParens(s"type $name$binders = $constructors in ${renderExpr(body, 0)}", parentPrec > 0)
    case ECon(name, typeArgs, args) =>
      val inst = if typeArgs.isEmpty then "" else typeArgs.map {
        case st: Stage => renderStage(st)
        case ty: Type => renderType(ty, 0)
      }.mkString("[", ", ", "]")
      name + inst + (if args.isEmpty then "" else args.map(renderExpr(_, 0)).mkString("(", ", ", ")"))
    case EMatch(scrutinee, cases) =>
      val branches = cases.map { c =>
        val binders = if c.binders.isEmpty then "" else c.binders.mkString("(", ", ", ")")
        s"| ${c.con}$binders => ${renderExpr(c.body, 0)}"
      }.mkString(" ")
      maybeParens(s"match ${renderExpr(scrutinee, 0)} with $branches", parentPrec > 0)

    case EIsApp(e) =>
      s"isApp(${renderExpr(e, 0)})"

    case EUnit => "()"
    case ENum(i) => i.toString
    case EFloat(d) => d.toString
    case EBool(true) => "true"
    case EBool(false) => "false"
    case EVar(name) => name
    case ELoc(l) => s"loc($l)"

private def renderType(ty: Type, parentPrec: Int): String = ty match
  case TUnit => "Unit"
  case TInt => "Int"
  case TFloat => "Float"
  case TBool => "Bool"
  case TRef(inner) => s"Ref[${renderType(inner, 0)}]"
  case TArr(t) => s"Array[${renderType(t, 0)}]"
  case TForallTy(typeVar, t, effect) =>
    val arrow = if effect == Pure then "." else s" =>[${renderStage(effect)}]"
    maybeParens(s"forall[$typeVar]$arrow ${renderType(t, 0)}", parentPrec > 0)
  case TExistsTy(typeVar, t) =>
    maybeParens(s"exists[$typeVar]. ${renderType(t, 0)}", parentPrec > 0)
  case TVar(typeVar) => typeVar
  case TCon(name, args) =>
    name + (if args.isEmpty then "" else args.map {
      case st: Stage => renderStage(st)
      case ty: Type => renderType(ty, 0)
    }.mkString("[", ", ", "]"))
  case TForallSt(s, body, constraints, effect) =>
    val arrow = if effect == Pure then "." else s" =>[${renderStage(effect)}]"
    maybeParens(s"forall[$s${renderConstraints(constraints)}]$arrow ${renderType(body, 0)}", parentPrec > 0)
  case TFun(arg, ret, effect) =>
    val arrow = if effect == Pure then "->" else s"->[${renderStage(effect)}]"
    maybeParens(s"${renderType(arg, 1)} $arrow ${renderType(ret, 0)}", parentPrec > 0)
  case TAt(t, SNum(1)) => renderType(t, parentPrec)
  case TAt(base, stage) =>
    maybeParens(s"${renderType(base, 2)} @ ${renderStage(stage)}", parentPrec > 1)

private def renderStage(stage: Stage): String =
  stage match
    case SNum(n) => n.toString
    case SVar(x) => x
    case SJoin(a, b) => s"(${renderStage(a)} | ${renderStage(b)})"
    case SCase(c, a, b) => s"case(${renderStage(c)}, ${renderStage(a)}, ${renderStage(b)})"

private def renderConstraints(constraints: List[StageConstraint]): String =
  if constraints.isEmpty then ""
  else constraints.map(c => s"${renderStage(c.lower)} <= ${renderStage(c.upper)}").mkString(": ", ", ", "")

private def renderStageValue(stage: Option[Stage]): String =
  stage match
    case Some(SNum(1)) => ""
    case Some(st) => s"@${renderStage(st)}"
    case None => ""

private def renderOp(op: String, stage: Option[Stage]): String =
  s"$op${renderStageValue(stage)}"

private def renderReturn(retTy: Option[Type]): String =
  retTy match
    case Some(ty) => s": ${renderType(ty, 0)}"
    case None => ""

private def renderLiftedFun(lam: ELam, stage: Stage, parentPrec: Int): String =
  val arg = lam.argTy.map(t => s": ${renderType(t, 0)}").getOrElse("")
  maybeParens(
    s"fun@${renderStage(stage)}(${lam.x}$arg)${renderReturn(lam.retTy)} => ${renderExpr(lam.body, 0)}",
    parentPrec > 0,
  )

private def renderAppArg(expr: Expr): String =
  if canRenderJuxtapositionArg(expr) then renderExpr(expr, 9)
  else s"(${renderExpr(expr, 0)})"

private def canRenderJuxtapositionArg(expr: Expr): Boolean =
  expr match
    case ENum(_) | EFloat(_) | EBool(_) | EVar(_) | ELift(_, _) | ERun(_) | EAlloc(_, _) | EIsApp(_) => true
    case ESApp(base, _) => canRenderJuxtapositionStageBase(base)
    case _ => false

private def canRenderJuxtapositionStageBase(expr: Expr): Boolean =
  expr match
    case ENum(_) | EFloat(_) | EBool(_) | EVar(_) | ELift(_, _) | ERun(_) | EAlloc(_, _) | EIsApp(_) => true
    case ESApp(base, _) => canRenderJuxtapositionStageBase(base)
    case _ => false

private def maybeParens(s: String, needParens: Boolean): String =
  if needParens then s"($s)" else s

private def opPrecedence(op: String): Int =
  op match
    case "*" | "/" => 5
    case "+" | "-" => 4
    case "<=" | ">=" | "<" | ">" | "==" | "!=" => 3
    case _ => 3

private def extractHeader(expr: Expr): Option[(List[HeaderBinder], Option[Type], Expr)] =
  val stripped =
    expr match
      case EAscribe(e, _) => e
      case other => other

  val binders = ArrayBuffer.empty[HeaderBinder]
  var current = stripped
  var retTy: Option[Type] = None
  var keepGoing = true

  while keepGoing do
    current match
      case ESLam(s, body, constraints) =>
        binders += HeaderBinder.Stage(s, constraints)
        current = body
      case ETLam(t, body) =>
        binders += HeaderBinder.TypeParam(t)
        current = body
      case ELam(x, argTy, body, lamRetTy) =>
        binders += HeaderBinder.Term(x, argTy)
        retTy = retTy.orElse(lamRetTy)
        current = body
      case _ =>
        keepGoing = false

  if binders.nonEmpty then Some((binders.toList, retTy, current))
  else None

private def renderHeader(binders: List[HeaderBinder]): String =
  val out = new StringBuilder
  var rest = binders

  while rest.nonEmpty do
    rest match
      case HeaderBinder.Stage(_, _) :: _ =>
        val stages = ArrayBuffer.empty[String]
        var constraints: List[StageConstraint] = Nil
        while rest.nonEmpty && rest.head.isInstanceOf[HeaderBinder.Stage] && constraints.isEmpty do
          rest.head match
            case HeaderBinder.Stage(name, cs) =>
              stages += name
              constraints = cs
            case _ => ()
          rest = rest.tail
        out.append(s"[${stages.mkString(", ")}${renderConstraints(constraints)}]")
      case HeaderBinder.TypeParam(_) :: _ =>
        val tyVars = ArrayBuffer.empty[String]
        while rest.nonEmpty && rest.head.isInstanceOf[HeaderBinder.TypeParam] do
          rest.head match
            case HeaderBinder.TypeParam(name) => tyVars += name
            case _ => ()
          rest = rest.tail
        out.append(s"[${tyVars.mkString(", ")}]")
      case HeaderBinder.Term(name, Some(ty)) :: tail =>
        out.append(s" ($name: ${renderType(ty, 0)})")
        rest = tail
      case HeaderBinder.Term(name, None) :: tail =>
        out.append(s" ($name)")
        rest = tail

  out.result()

private def collectStageLambdas(expr: Expr): (Expr, List[(String, List[StageConstraint])]) =
  val stages = ArrayBuffer.empty[(String, List[StageConstraint])]
  var current = expr
  var keepGoing = true
  while keepGoing do
    current match
      case ESLam(s, body, constraints) =>
        stages += ((s, constraints))
        current = body
      case _ =>
        keepGoing = false
  (current, stages.toList)

private def collectBracketApps(expr: Expr): (Expr, List[Stage | Type]) =
  expr match
    case ESApp(e, st) =>
      val (base, args) = collectBracketApps(e)
      (base, args :+ st)
    case ETApp(e, argTy) =>
      val (base, args) = collectBracketApps(e)
      (base, args :+ argTy)
    case _ => (expr, Nil)

private def collectTypeLambdas(expr: Expr): (Expr, List[String]) =
  val tyVars = ArrayBuffer.empty[String]
  var current = expr
  var keepGoing = true
  while keepGoing do
    current match
      case ETLam(t, body) =>
        tyVars += t
        current = body
      case _ =>
        keepGoing = false
  (current, tyVars.toList)
