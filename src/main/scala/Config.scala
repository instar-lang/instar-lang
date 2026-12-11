package instar

import java.nio.file.Path

object Config:
  enum Mode:
    case Core, Elab

  var mode: Mode = Mode.Elab
  var emitC: Boolean = false
  var sourceFile: Option[Path] = None
  var program: Option[String] = None
  // Enables inferring of stage application arguments
  var inferStApp: Boolean = false

  def resetCliState(): Unit =
    mode = Mode.Elab
    emitC = false
    sourceFile = None
    program = None
    inferStApp = false
