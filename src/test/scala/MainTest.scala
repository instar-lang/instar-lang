package instar

import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.nio.charset.StandardCharsets
import java.nio.file.Files
import java.nio.file.Path

import munit.FunSuite
import instar.typing.TypeException

class MainTest extends FunSuite:
  private def captureStdout(thunk: => Unit): String =
    val buffer = ByteArrayOutputStream()
    Console.withOut(PrintStream(buffer)) {
      thunk
    }
    buffer.toString(StandardCharsets.UTF_8).trim

  private def deleteIfExists(path: Path): Unit =
    Files.deleteIfExists(path)

  test("main evaluates inline programs via --program") {
    val out = captureStdout {
      main(Array("--program", "let x = 41 in x + 1"))
    }
    assert(out.contains("Some(TInt)"))
    assert(out.contains("42"))
  }

  test("main evaluates an explicitly instantiated constructor") {
    val out = captureStdout {
      main(Array("--program", "type Box[A] = MkBox(A) in match MkBox[Int](3) with | MkBox(x) => x"))
    }
    assert(out.linesIterator.toList.lastOption.contains("3"))
  }

  test("main elaborates mixed-stage inline programs") {
    val out = captureStdout {
      main(Array("--program", "run(lift[2](1) + 2)"))
    }
    assert(out.contains("Some(TInt)"))
    assert(out.linesIterator.toList.lastOption.contains("3"))
  }

  test("main runs explicitly staged source in core mode") {
    val out = captureStdout {
      main(Array("--core", "--program", "let x = 41 in x +@1 1"))
    }
    assert(out.contains("Typed Core Program"))
    assert(out.contains("Some(TInt)"))
    assert(out.linesIterator.toList.lastOption.contains("42"))
  }

  test("core mode rejects omitted operation stages") {
    val error = intercept[TypeException] {
      captureStdout {
        main(Array("--core", "--program", "1 + 2"))
      }
    }
    assertEquals(error.getMessage, "core binary operations require an explicit stage")
  }

  test("core mode rejects a code generation effect with a stage-1 program result") {
    val error = intercept[TypeException] {
      captureStdout {
        main(Array("--core", "--program", "let x = lift[2](1) in 2"))
      }
    }
    assertEquals(error.getMessage, "top-level result stage is incompatible with the inferred effect")
  }

  test("core mode rejects operands that need elaboration") {
    intercept[TypeException] {
      captureStdout {
        main(Array("--program", "run(lift[2](1) +@2 2)", "--core"))
      }
    }
  }

  test("main runs core source files") {
    val source = Files.createTempFile("instar-core-", ".instar")
    try
      Files.writeString(source, "40 +@1 2", StandardCharsets.UTF_8)
      val out = captureStdout {
        main(Array("--core", source.toString))
      }
      assert(out.contains("Typed Core Program"))
      assert(out.linesIterator.toList.lastOption.contains("42"))
    finally
      deleteIfExists(source)
  }

  test("each invocation defaults to elaboration") {
    val coreOutput = captureStdout {
      main(Array("--core", "--program", "40 +@1 2"))
    }
    assert(coreOutput.linesIterator.toList.lastOption.contains("42"))

    val out = captureStdout {
      main(Array("-e", "run(lift[2](40) + 2)"))
    }
    assert(out.contains("Elaborated Program"))
    assert(out.linesIterator.toList.lastOption.contains("42"))
  }

  test("main rejects the removed --no-elab option") {
    val error = intercept[IllegalArgumentException] {
      main(Array("--no-elab", "--program", "1"))
    }
    assert(error.getMessage.startsWith("Unknown option `--no-elab`."))
  }

  test("main compiles and runs inline programs via --emit-c --program") {
    val cFile = inlineCOutputPath
    val exeFile = inlineExecutableOutputPath

    try
      deleteIfExists(cFile)
      deleteIfExists(exeFile)

      val out = captureStdout {
        main(Array("--emit-c", "--program", "lift[2](1) +@2 lift[2](2)"))
      }

      assert(Files.exists(cFile))
      assert(Files.exists(exeFile))
      assert(out.contains(s"Wrote C code to ${cFile.toAbsolutePath}"))
      assert(out.contains(s"Built executable at ${exeFile.toAbsolutePath}"))
      assert(out.linesIterator.toList.lastOption.contains("3"))
    finally
      deleteIfExists(cFile)
      deleteIfExists(exeFile)
  }

  test("main compiles and runs inline programs via --program --emit-c") {
    val cFile = inlineCOutputPath
    val exeFile = inlineExecutableOutputPath

    try
      deleteIfExists(cFile)
      deleteIfExists(exeFile)

      val out = captureStdout {
        main(Array("--program", "lift[2](2) +@2 lift[2](3)", "--emit-c"))
      }

      assert(Files.exists(cFile))
      assert(Files.exists(exeFile))
      assert(out.contains(s"Wrote C code to ${cFile.toAbsolutePath}"))
      assert(out.contains(s"Built executable at ${exeFile.toAbsolutePath}"))
      assert(out.linesIterator.toList.lastOption.contains("5"))
    finally
      deleteIfExists(cFile)
      deleteIfExists(exeFile)
  }

  test("main compiles and runs core programs via --emit-c") {
    val cFile = inlineCOutputPath
    val exeFile = inlineExecutableOutputPath

    try
      deleteIfExists(cFile)
      deleteIfExists(exeFile)

      val out = captureStdout {
        main(Array("--core", "--emit-c", "--program", "lift[2](1) +@2 lift[2](2)"))
      }

      assert(Files.exists(cFile))
      assert(Files.exists(exeFile))
      assert(out.contains("Typed Core Program"))
      assert(out.linesIterator.toList.lastOption.contains("3"))
    finally
      deleteIfExists(cFile)
      deleteIfExists(exeFile)
  }
