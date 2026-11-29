module

public import Demos.Scheme.Corpus.Case

@[expose] public section

/-! The corpus programs of the family of ports, input, and output (track D), which
`Demos.Scheme.Corpus.all` holds after those of the floating-point family.  A program's expected
text is its output, then the text of its value or fault, as the export `run` writes them, with an
empty console input. -/

namespace Demos.Scheme.Corpus.Ports

def all : List Case :=
  [⟨"write-string", "(write \"a\\\"b\")", 0, "\"a\\\"b\"#<unspecified>"⟩,
    ⟨"display-string", "(display \"a\\\"b\")", 0, "a\"b#<unspecified>"⟩,
    ⟨"write-chars", "(write #\\a) (write #\\space) (display #\\b) (write-char #\\c) 'end", 0,
      "#\\a#\\spacebcend"⟩,
    ⟨"newline", "(display 1) (newline) (display 2) 3", 0, "1\n23"⟩,
    ⟨"write-list", "(write '(1 \"s\" #\\c (2 . 3) #(4 \"t\")))", 0,
      "(1 \"s\" #\\c (2 . 3) #(4 \"t\"))#<unspecified>"⟩,
    ⟨"display-list", "(display '(1 \"s\" #\\c (2 . 3) #(4 \"t\")))", 0,
      "(1 s c (2 . 3) #(4 t))#<unspecified>"⟩,
    ⟨"abbc", "(define k #f)
(define visited #f)
(display \"A\")
(call/cc (lambda (c) (set! k c)))
(display \"B\")
(if visited (display \"C\") (begin (set! visited #t) (k #f)))", 0, "ABBC#<unspecified>"⟩,
    ⟨"output-before-error", "(display \"x\") (car '())", 3, "xwrong type of argument"⟩,
    ⟨"output-port-argument", "(write 1 2)", 3, "wrong type of argument"⟩,
    ⟨"write-char-type", "(write-char 5)", 3, "wrong type of argument"⟩,
    ⟨"write-arity", "(write)", 3, "wrong number of arguments"⟩,
    ⟨"read-char-eof", "(read-char)", 0, "#<eof>"⟩,
    ⟨"eof-objects", "(list (eof-object? (read-char)) (eof-object? (peek-char)) (eof-object? (read)) (eof-object? 'x))",
      0, "(#t #t #t #f)"⟩,
    ⟨"input-port-argument", "(read-char 'p)", 3, "wrong type of argument"⟩,
    ⟨"map-display", "(map display '(1 2 3))", 0,
      "123(#<unspecified> #<unspecified> #<unspecified>)"⟩,
    ⟨"for-each-write-char", "(for-each write-char (list #\\o #\\k)) 0", 0, "ok0"⟩,
    ⟨"output-before-syntax-error", "(display \"x\") (if)", 2, "xbad form: if"⟩,
    ⟨"output-before-restriction", "(display \"x\") (/ 1 2)", 4, "xnon-integer result"⟩,
    ⟨"display-dotted", "(display '(1 . \"a\"))", 0, "(1 . a)#<unspecified>"⟩,
    ⟨"display-vector-char", "(display '#(#\\a \"b\"))", 0, "#(a b)#<unspecified>"⟩,
    ⟨"display-nested", "(display '((\"s\" #\\t)))", 0, "((s t))#<unspecified>"⟩,
    ⟨"write-backslash", "(write \"a\\\\b\")", 0, "\"a\\\\b\"#<unspecified>"⟩,
    ⟨"output-operand-order", "(write (begin (display \"a\") 1) (begin (display \"b\") 'p))", 3,
      "abwrong type of argument"⟩,
    ⟨"output-arity-after-operands", "(write (display \"a\") 1 2)", 3, "awrong number of arguments"⟩,
    ⟨"newline-value", "(newline)", 0, "\n#<unspecified>"⟩,
    ⟨"write-char-value", "(write-char #\\a)", 0, "a#<unspecified>"⟩,
    ⟨"port-arguments", "(list (newline 1))", 3, "wrong type of argument"⟩,
    ⟨"eof-eqv", "(eqv? (read-char) (read))", 0, "#t"⟩,
    ⟨"port-predicates", "(list (input-port? (current-input-port)) (output-port? (current-output-port))
  (input-port? (current-output-port)) (output-port? 'x) (eq? (current-input-port) (current-input-port)))",
      0, "(#t #t #f #f #t)"⟩,
    ⟨"write-port", "(write (current-input-port))", 0, "#<port>#<unspecified>"⟩,
    ⟨"explicit-console-ports", "(display \"a\" (current-output-port)) (newline (current-output-port))
(write-char #\\b (current-output-port)) (read-char (current-input-port))", 0, "a\nb#<eof>"⟩,
    ⟨"open-without-files", "(open-input-file \"f\")", 3, "cannot open file"⟩,
    ⟨"open-output-without-files", "(display 1) (open-output-file \"f\")", 3, "1cannot open file"⟩,
    ⟨"call-with-file-without-files", "(call-with-input-file \"f\" read)", 3, "cannot open file"⟩,
    ⟨"call-with-file-type", "(call-with-output-file 5 car)", 3, "wrong type of argument"⟩,
    ⟨"load-without-files", "(load \"f\")", 3, "cannot open file"⟩,
    ⟨"closed-console-output", "(close-output-port (current-output-port)) (display 1)", 3, "closed port"⟩,
    ⟨"closed-console-input", "(close-input-port (current-input-port)) (close-input-port (current-input-port))
(read-char)", 3, "closed port"⟩,
    ⟨"close-port-direction", "(close-input-port (current-output-port))", 3, "wrong type of argument"⟩,
    ⟨"current-port-arity", "(current-input-port 1)", 3, "wrong number of arguments"⟩]

end Demos.Scheme.Corpus.Ports
