package instar.egg

import instar.Counter.fresh
import instar.syntax.*
import instar.syntax.Expr.*
import scala.annotation.tailrec
import scala.collection.immutable.{ListSet, VectorMap}
import scala.collection.mutable

type EClassId = Int
type Cache = Map[EClassId, Expr]

enum ENode:
  case Unit
  case Num(value: Int)
  case Bool(value: Boolean)
  case Var(name: String)
  case BinOp(op: String, left: EClassId, right: EClassId)
  case UnaryOp(op: String, arg: EClassId)
  case Lam(param: String, argTy: Option[Type], body: Expr, retTy: Option[Type])

  def isPure: Boolean = this match
    case BinOp("/", _, _) => false
    case _ => true

  def isAtom: Boolean = this match
    case Unit | Num(_) | Bool(_) | Var(_) => true
    case _ => false

  def children: List[EClassId] = this match
    case BinOp(_, a, b) => List(a, b)
    case UnaryOp(_, a) => List(a)
    case _ => Nil

  def mapChildren(f: EClassId => EClassId): ENode = this match
    case BinOp(op, a, b) => BinOp(op, f(a), f(b))
    case UnaryOp(op, a) => UnaryOp(op, f(a))
    case _ => this

import ENode.*

case class EGraph(
  classes: VectorMap[EClassId, ListSet[ENode]],
  parents: Map[EClassId, EClassId],
  memo: Map[ENode, EClassId],
  nextId: EClassId
):
  lazy val best: Map[EClassId, ENode] = bestNodes(this)

case class Egg(
  eg: EGraph = empty,
  cache: Cache = Map.empty
):
  def addNode(node: ENode): (EClassId, Egg) =
    val (id, eg1) = add(eg, node)
    (id, copy(eg = eg1))

  def addVariable(prefix: String = "x"): (String, EClassId, Egg) =
    val name = freshName(eg, cache, prefix)
    val (id, egg1) = addNode(Var(name))
    (name, id, egg1)

  def bindResult(): (String, EClassId, Egg) =
    val (name, id, egg1) = addVariable()
    (name, id, egg1.copy(cache = cache.updated(id, EVar(name))))

  def bindClass(id: EClassId): (String, Egg) =
    val name = freshName(eg, cache)
    val root = find(eg, id)
    (name, copy(cache = cache.updated(root, EVar(name))))

  def lookup(id: EClassId): Option[Expr] =
    val root = find(eg, id)
    cache.get(root) match
      case Some(t) => Some(t)
      case None if eg.best(root).isAtom => Some(toExpr(root))
      case None => None

  def toExpr(id: EClassId): Expr =
    buildExpr(eg, id, childId => lookup(childId).get)

  def saturated: Egg =
    val eg1 = saturate(eg)
    val cache1 = cache.map { case (id, t) => find(eg1, id) -> t }
    Egg(eg1, cache1)

  def idsToBind(id: EClassId): List[EClassId] =
    select(eg, id, cache.keySet).iterator.collect {
      case (selectedId, node) if !node.isAtom => selectedId
    }.toList

val empty: EGraph = EGraph(VectorMap.empty, Map.empty, Map.empty, 0)

@tailrec
def find(eg: EGraph, id: EClassId): EClassId =
  eg.parents.get(id) match
    case Some(parent) => find(eg, parent)
    case None => id

def canonical(eg: EGraph, node: ENode): ENode =
  node.mapChildren(find(eg, _))

def add(eg: EGraph, node: ENode): (EClassId, EGraph) =
  require(node.isPure)
  val key = canonical(eg, node)
  eg.memo.get(key) match
    case Some(id) => (id, eg)
    case None =>
      val id = eg.nextId
      require(key.children.forall(eg.classes.contains))
      val classes = eg.classes.updated(id, ListSet(key))
      (id, eg.copy(classes = classes, memo = eg.memo.updated(key, id), nextId = id + 1))

def union(eg: EGraph, id1: EClassId, id2: EClassId): EGraph =
  val root1 = find(eg, id1)
  val root2 = find(eg, id2)
  if root1 == root2 then eg
  else rebuild(merge(eg, root1, root2))

def equate(eg: EGraph, id: EClassId, node: ENode): EGraph =
  require(node.isPure)
  val root = find(eg, id)
  val key = canonical(eg, node)
  eg.memo.get(key) match
    case Some(otherId) => union(eg, root, otherId)
    case None =>
      require(key.children.forall(eg.classes.contains))
      val classes = eg.classes.updated(root, eg.classes(root) + key)
      eg.copy(classes = classes, memo = eg.memo.updated(key, root))

def merge(eg: EGraph, root1: EClassId, root2: EClassId): EGraph =
  val (keep, drop) =
    if eg.classes(root1).size >= eg.classes(root2).size then (root1, root2)
    else (root2, root1)
  val nodes = eg.classes(keep) ++ eg.classes(drop)
  eg.copy(classes = eg.classes.removed(drop).updated(keep, nodes),
          parents = eg.parents.updated(drop, keep))

// Merging children can make their parents congruent.
@tailrec
def rebuild(eg: EGraph): EGraph =
  val memo = mutable.Map.empty[ENode, EClassId]
  val collisions = mutable.ListBuffer.empty[(EClassId, EClassId)]
  val classes = eg.classes.map { case (id, nodes) =>
    val canonicalNodes = nodes.map(canonical(eg, _))
    for node <- canonicalNodes do
      val owner = memo.getOrElseUpdate(node, id)
      if owner != id then collisions += ((owner, id))
    (id, canonicalNodes)
  }
  val clean = eg.copy(classes = classes, memo = memo.toMap)
  if collisions.isEmpty then clean
  else
    val merged = collisions.foldLeft(clean) { case (g, (id1, id2)) =>
      val root1 = find(g, id1)
      val root2 = find(g, id2)
      if root1 == root2 then g else merge(g, root1, root2)
    }
    rebuild(merged)

def saturate(eg: EGraph): EGraph =
  saturate(eg, rewrite)

@tailrec
def saturate(
  eg: EGraph,
  rewrite: (EGraph, EClassId, ENode) => EGraph
): EGraph =
  val next = eg.classes.foldLeft(eg) { case (g, (id, nodes)) =>
    nodes.foldLeft(g)((g1, node) => rewrite(g1, id, node))
  }
  if next == eg then eg else saturate(next, rewrite)

// A class can contain itself after a rewrite such as x + 0 = x.
def bestNodes(eg: EGraph): Map[EClassId, ENode] =
  val costs = mutable.Map.empty[EClassId, BigInt]
  val best = mutable.Map.empty[EClassId, ENode]
  var changed = true
  while changed do
    changed = false
    for
      (id, nodes) <- eg.classes
      node <- nodes
      if node.children.forall(costs.contains)
    do
      val cost = node.children.map(costs).sum + 1
      if costs.get(id).forall(_ > cost) then
        costs(id) = cost
        best(id) = node
        changed = true
  best.toMap

def select(eg: EGraph, id: EClassId, bound: Set[EClassId] = Set.empty): VectorMap[EClassId, ENode] =
  var selected = VectorMap.empty[EClassId, ENode]

  def visit(currentId: EClassId): Unit =
    if !bound.contains(currentId) && !selected.contains(currentId) then
      val node = eg.best(currentId)
      node.children.foreach(visit)
      selected = selected.updated(currentId, node)

  visit(find(eg, id))
  selected

def freshName(eg: EGraph, cache: Cache = Map.empty, prefix: String = "x"): String =
  var name = fresh(prefix)
  while eg.memo.contains(Var(name)) || cache.valuesIterator.contains(EVar(name)) do
    name = fresh(prefix)
  name

def buildExpr(eg: EGraph, id: EClassId, ref: EClassId => Expr): Expr =
  eg.best(find(eg, id)) match
    case Unit => EUnit
    case Num(i) => ENum(i)
    case Bool(b) => EBool(b)
    case Var(x) => EVar(x)
    case BinOp(op, a, b) => EBinOp1(op, ref(a), ref(b))
    case UnaryOp(op, a) => EUnaryOp1(op, ref(a))
    case Lam(x, argTy, body, retTy) => ELam(x, argTy, body, retTy)

def extract(eg: EGraph, id: EClassId): Expr =
  val selected = select(eg, id)
  val names = selected.collect {
    case (selectedId, node) if !node.isAtom => selectedId -> freshName(eg)
  }

  def ref(selectedId: EClassId): Expr =
    if selected(selectedId).isAtom then buildExpr(eg, selectedId, ref)
    else EVar(names(selectedId))

  val result = ref(find(eg, id))
  names.foldRight(result) { case ((selectedId, name), body) =>
    ELet(name, buildExpr(eg, selectedId, ref), body)
  }
