module

public import Demos.Scheme.Corpus.Case

@[expose] public section

/-! The corpus programs of the family of strings, characters, and symbols and the other
milestone-4 data procedures (track B), which `Demos.Scheme.Corpus.all` holds after the programs
of milestones 1 and 2.  The cases whose names begin with `r4rstest` are the tests of sections 6.2
to 6.8 of Aubrey Jaffer's `r4rstest.scm` that use only essential features, with the integer cases
of its numeric conversions and the tests of `string->list`, `list->string`, `vector->list`, and
`list->vector` from its procedure `test-sc4`, each program the list of a section's tested
expressions and its expected text the list of the suite's expected values.  The journal names the
suite's source and the tests left out. -/

namespace Demos.Scheme.Corpus.Strings

def all : List Case := [
  ⟨"r4rstest-6.2-eqv-a",
    "(define gen-counter (lambda () (let ((n 0)) (lambda () (set! n (+ n 1)) n))))
(list (eqv? 'a 'a) (eqv? 'a 'b) (eqv? 2 2) (eqv? '() '()) (eqv? '10000 '10000) (eqv?
  (cons 1 2) (cons 1 2)) (eqv? (lambda () 1) (lambda () 2)) (eqv? #f 'nil))",
    0, "(#t #f #t #t #t #f #f #f)"⟩,
  ⟨"r4rstest-6.2-eqv-b",
    "(define gen-counter (lambda () (let ((n 0)) (lambda () (set! n (+ n 1)) n))))
(list (let ((p (lambda (x) x))) (eqv? p p)) (let ((g (gen-counter))) (eqv? g g))
  (eqv? (gen-counter) (gen-counter)) (letrec ((f (lambda () (if (eqv? f g) 'f
  'both))) (g (lambda () (if (eqv? f g) 'g 'both))))
    (eqv? f g)))", 0, "(#t #t #f #f)"⟩,
  ⟨"r4rstest-6.2-eq",
    "(list (eq? 'a 'a) (eq? (list 'a) (list 'a)) (eq? '() '()) (eq? car car)
  (let ((x '(a))) (eq? x x)) (let ((x '#())) (eq? x x)) (let ((x (lambda (x) x)))
  (eq? x x)))", 0, "(#t #f #t #t #t #t #t)"⟩,
  ⟨"r4rstest-6.2-agreement",
    "(define agree (lambda (a b) (eq? (eq? a b) (eqv? a b))))
(list (agree '#f '#f) (agree '#t '#t) (agree '#t '#f) (agree '(a) '(a)) (agree '(a)
  '(b))
  (agree car car) (agree car cdr) (agree (list 'a) (list 'a)) (agree (list 'a) (list
  'b))
  (agree '#(a) '#(a)) (agree '#(a) '#(b)) (agree \"abc\" \"abc\") (agree \"abc\" \"abz\"))",
    0, "(#t #t #t #t #t #t #t #t #t #t #t #t #t)"⟩,
  ⟨"r4rstest-6.2-equal",
    "(list (equal? 'a 'a) (equal? '(a) '(a)) (equal? '(a (b) c) '(a (b) c))
  (equal? \"abc\" \"abc\") (equal? 2 2))", 0, "(#t #t #t #t #t)"⟩,
  ⟨"r4rstest-6.3-pairs",
    "(define x (list 'a 'b 'c))
(define y x)
(define before (list? y))
(set-cdr! x 4)
(list '(a . (b . (c . (d . (e . ()))))) before x (eqv? x y) '(a . (b . (c . d)))
  (list? y)
  (let ((x (list 'a))) (set-cdr! x x) (list? x)))",
    0, "((a b c d e) #t (a . 4) #t (a b c . d) #f #f)"⟩,
  ⟨"r4rstest-6.3-cons",
    "(list (cons 'a '()) (cons '(a) '(b c d)) (cons \"a\" '(b c)) (cons 'a 3) (cons '(a b)
  'c)
  (car '(a b c)) (car '((a) b c d)) (car '(1 . 2)) (cdr '((a) b c d)) (cdr '(1 . 2))
  (list 'a (+ 3 4) 'c) (list))",
    0, "((a) ((a) b c d) (\"a\" b c) (a . 3) ((a b) . c) a (a) 1 (b c d) 2 (a 7 c) ())"⟩,
  ⟨"r4rstest-6.3-lists",
    "(list (length '(a b c)) (length '(a (b) (c d e))) (length '()) (append '(x) '(y))
  (append '(a) '(b c d)) (append '(a (b)) '((c))) (append) (append '(a b) '(c . d))
  (append '() 'a) (reverse '(a b c)) (reverse '(a (b c) d (e (f)))) (list-ref '(a b
  c d) 2))",
    0, "(3 3 0 (x y) (a b c d) (a (b) (c)) () (a b c . d) a (c b a) ((e (f)) d (b c) a) c)"⟩,
  ⟨"r4rstest-6.3-members-a",
    "(define e '((a 1) (b 2) (c 3)))
(list (memq 'a '(a b c)) (memq 'b '(a b c)) (memq 'a '(b c d)) (memq (list 'a) '(b
  (a) c)) (member (list 'a) '(b (a) c)) (memv 101 '(100 101 102)) (assq 'a e) (assq
  'b e))", 0, "((a b c) (b c) #f #f ((a) c) (101 102) (a 1) (b 2))"⟩,
  ⟨"r4rstest-6.3-members-b",
    "(define e '((a 1) (b 2) (c 3)))
(list (assq 'd e) (assq (list 'a) '(((a)) ((b)) ((c)))) (assoc (list 'a) '(((a))
  ((b)) ((c)))) (assv 5 '((2 3) (5 7) (11 13))))", 0, "(#f #f ((a)) (5 7))"⟩,
  ⟨"r4rstest-6.4-a",
    "(define x (string #\\a #\\b))
(define y (string->symbol x))
(string-set! x 0 #\\c)
(list (symbol? (car '(a b))) (string=? (symbol->string 'a) (symbol->string 'A)) (or
  (string=? (symbol->string 'a) \"A\") (string=? (symbol->string 'A) \"a\"))
  (symbol->string 'flying-fish) (symbol->string 'Martin) (symbol->string
  (string->symbol \"Malvina\")) (eq? 'a 'A) x)",
    0, "(#t #t #t \"flying-fish\" \"martin\" \"Malvina\" #t \"cb\")"⟩,
  ⟨"r4rstest-6.4-b",
    "(define x (string #\\a #\\b))
(define y (string->symbol x))
(string-set! x 0 #\\c)
(list (symbol->string y) (eq? y (string->symbol \"ab\")) (eq? 'mISSISSIppi
  'mississippi) (eq? 'bitBlt (string->symbol \"bitBlt\")) (string->symbol
  (symbol->string 'JollyWog)))", 0, "(\"ab\" #t #t #f jollywog)"⟩,
  ⟨"r4rstest-6.5.6-a",
    "(list (number->string 0) (number->string 100) (number->string 256 16)
  (string->number \"100\") (string->number \"100\" 16) (string->number \"\")
  (string->number \".\") (string->number \"d\"))", 0, "(\"0\" \"100\" \"100\" 100 256 #f #f #f)"⟩,
  ⟨"r4rstest-6.5.6-b",
    "(list (string->number \"D\") (string->number \"i\") (string->number \"I\") (string->number
  \"3i\") (string->number \"3I\") (string->number \"33i\") (string->number \"33I\")
  (string->number \"3.3i\"))", 0, "(#f #f #f #f #f #f #f #f)"⟩,
  ⟨"r4rstest-6.5.6-c",
    "(list (string->number \"3.3I\") (string->number \"-\") (string->number \"+\") (or (not
  (string->number \"80000000\" 16)) (positive? (string->number \"80000000\" 16))) (or
  (not (string->number \"-80000000\" 16)) (negative? (string->number \"-80000000\"
  16))))", 0, "(#f #f #f #t #t)"⟩,
  ⟨"r4rstest-6.6-compare-a",
    "(list (eqv? '#\\  #\\Space) (eqv? #\\space '#\\Space) (char? #\\a) (char? #\\() (char?
  #\\space) (char? '#\\newline) (char=? #\\A #\\B) (char=? #\\a #\\b))",
    0, "(#t #t #t #t #t #t #f #f)"⟩,
  ⟨"r4rstest-6.6-compare-b",
    "(list (char=? #\\9 #\\0) (char=? #\\A #\\A) (char<? #\\A #\\B) (char<? #\\a #\\b) (char<?
  #\\9 #\\0) (char<? #\\A #\\A) (char>? #\\A #\\B) (char>? #\\a #\\b))",
    0, "(#f #t #t #t #f #f #f #f)"⟩,
  ⟨"r4rstest-6.6-compare-c",
    "(list (char>? #\\9 #\\0) (char>? #\\A #\\A) (char<=? #\\A #\\B) (char<=? #\\a #\\b) (char<=?
  #\\9 #\\0) (char<=? #\\A #\\A) (char>=? #\\A #\\B) (char>=? #\\a #\\b))",
    0, "(#t #f #t #t #f #t #f #f)"⟩,
  ⟨"r4rstest-6.6-compare-d", "(list (char>=? #\\9 #\\0) (char>=? #\\A #\\A))", 0, "(#t #t)"⟩,
  ⟨"r4rstest-6.6-ci-a",
    "(list (char-ci=? #\\A #\\B) (char-ci=? #\\a #\\B) (char-ci=? #\\A #\\b) (char-ci=? #\\a
  #\\b) (char-ci=? #\\9 #\\0) (char-ci=? #\\A #\\A) (char-ci=? #\\A #\\a) (char-ci<? #\\A
  #\\B))", 0, "(#f #f #f #f #f #t #t #t)"⟩,
  ⟨"r4rstest-6.6-ci-b",
    "(list (char-ci<? #\\a #\\B) (char-ci<? #\\A #\\b) (char-ci<? #\\a #\\b) (char-ci<? #\\9
  #\\0) (char-ci<? #\\A #\\A) (char-ci<? #\\A #\\a) (char-ci>? #\\A #\\B) (char-ci>? #\\a
  #\\B))", 0, "(#t #t #t #f #f #f #f #f)"⟩,
  ⟨"r4rstest-6.6-ci-c",
    "(list (char-ci>? #\\A #\\b) (char-ci>? #\\a #\\b) (char-ci>? #\\9 #\\0) (char-ci>? #\\A
  #\\A) (char-ci>? #\\A #\\a) (char-ci<=? #\\A #\\B) (char-ci<=? #\\a #\\B) (char-ci<=? #\\A
  #\\b))", 0, "(#f #f #t #f #f #t #t #t)"⟩,
  ⟨"r4rstest-6.6-ci-d",
    "(list (char-ci<=? #\\a #\\b) (char-ci<=? #\\9 #\\0) (char-ci<=? #\\A #\\A) (char-ci<=? #\\A
  #\\a) (char-ci>=? #\\A #\\B) (char-ci>=? #\\a #\\B) (char-ci>=? #\\A #\\b) (char-ci>=?
  #\\a #\\b))", 0, "(#t #f #t #t #f #f #f #f)"⟩,
  ⟨"r4rstest-6.6-ci-e",
    "(list (char-ci>=? #\\9 #\\0) (char-ci>=? #\\A #\\A) (char-ci>=? #\\A #\\a))", 0, "(#t #t #t)"⟩,
  ⟨"r4rstest-6.6-classes-a",
    "(list (char-alphabetic? #\\a) (char-alphabetic? #\\A) (char-alphabetic? #\\z)
  (char-alphabetic? #\\Z) (char-alphabetic? #\\0) (char-alphabetic? #\\9)
  (char-alphabetic? #\\space) (char-alphabetic? #\\;))", 0, "(#t #t #t #t #f #f #f #f)"⟩,
  ⟨"r4rstest-6.6-classes-b",
    "(list (char-numeric? #\\a) (char-numeric? #\\A) (char-numeric? #\\z) (char-numeric?
  #\\Z) (char-numeric? #\\0) (char-numeric? #\\9) (char-numeric? #\\space)
  (char-numeric? #\\;))", 0, "(#f #f #f #f #t #t #f #f)"⟩,
  ⟨"r4rstest-6.6-classes-c",
    "(list (char-whitespace? #\\a) (char-whitespace? #\\A) (char-whitespace? #\\z)
  (char-whitespace? #\\Z) (char-whitespace? #\\0) (char-whitespace? #\\9)
  (char-whitespace? #\\space) (char-whitespace? #\\;))", 0, "(#f #f #f #f #f #f #t #f)"⟩,
  ⟨"r4rstest-6.6-classes-d",
    "(list (char-upper-case? #\\0) (char-upper-case? #\\9) (char-upper-case? #\\space)
  (char-upper-case? #\\;) (char-lower-case? #\\0) (char-lower-case? #\\9)
  (char-lower-case? #\\space) (char-lower-case? #\\;))", 0, "(#f #f #f #f #f #f #f #f)"⟩,
  ⟨"r4rstest-6.6-classes-e",
    "(list (integer->char (char->integer #\\.)) (integer->char (char->integer #\\A))
  (integer->char (char->integer #\\a)) (char-upcase #\\A) (char-upcase #\\a)
  (char-downcase #\\A) (char-downcase #\\a))", 0, "(#\\. #\\A #\\a #\\A #\\A #\\a #\\a)"⟩,
  ⟨"r4rstest-6.7-basics-a",
    "(define f (make-string 3 #\\*))
(list (string? \"The word \\\"recursion\\\\\\\" has many meanings.\") (begin (string-set! f
  0 #\\?) f) (string #\\a #\\b #\\c) (string) (string-length \"abc\") (string-ref \"abc\" 0)
  (string-ref \"abc\" 2) (string-length \"\"))", 0, "(#t \"?**\" \"abc\" \"\" 3 #\\a #\\c 0)"⟩,
  ⟨"r4rstest-6.7-basics-b",
    "(define f (make-string 3 #\\*))
(list (substring \"ab\" 0 0) (substring \"ab\" 1 1) (substring \"ab\" 2 2) (substring \"ab\"
  0 1) (substring \"ab\" 1 2) (substring \"ab\" 0 2) (string-append \"foo\" \"bar\")
  (string-append \"foo\"))", 0, "(\"\" \"\" \"\" \"a\" \"b\" \"ab\" \"foobar\" \"foo\")"⟩,
  ⟨"r4rstest-6.7-basics-c",
    "(define f (make-string 3 #\\*))
(list (string-append \"foo\" \"\") (string-append \"\" \"foo\") (string-append) (make-string
  0))", 0, "(\"foo\" \"foo\" \"\" \"\")"⟩,
  ⟨"r4rstest-6.7-compare-a",
    "(list (string=? \"\" \"\") (string<? \"\" \"\") (string>? \"\" \"\") (string<=? \"\" \"\")
  (string>=? \"\" \"\") (string-ci=? \"\" \"\") (string-ci<? \"\" \"\") (string-ci>? \"\" \"\"))",
    0, "(#t #f #f #t #t #t #f #f)"⟩,
  ⟨"r4rstest-6.7-compare-b",
    "(list (string-ci<=? \"\" \"\") (string-ci>=? \"\" \"\") (string=? \"A\" \"B\") (string=? \"a\"
  \"b\") (string=? \"9\" \"0\") (string=? \"A\" \"A\") (string<? \"A\" \"B\") (string<? \"a\" \"b\"))",
    0, "(#t #t #f #f #f #t #t #t)"⟩,
  ⟨"r4rstest-6.7-compare-c",
    "(list (string<? \"9\" \"0\") (string<? \"A\" \"A\") (string>? \"A\" \"B\") (string>? \"a\" \"b\")
  (string>? \"9\" \"0\") (string>? \"A\" \"A\") (string<=? \"A\" \"B\") (string<=? \"a\" \"b\"))",
    0, "(#f #f #f #f #t #f #t #t)"⟩,
  ⟨"r4rstest-6.7-compare-d",
    "(list (string<=? \"9\" \"0\") (string<=? \"A\" \"A\") (string>=? \"A\" \"B\") (string>=? \"a\"
  \"b\") (string>=? \"9\" \"0\") (string>=? \"A\" \"A\"))", 0, "(#f #t #f #f #t #t)"⟩,
  ⟨"r4rstest-6.7-ci-a",
    "(list (string-ci=? \"A\" \"B\") (string-ci=? \"a\" \"B\") (string-ci=? \"A\" \"b\") (string-ci=?
  \"a\" \"b\") (string-ci=? \"9\" \"0\") (string-ci=? \"A\" \"A\") (string-ci=? \"A\" \"a\")
  (string-ci<? \"A\" \"B\"))", 0, "(#f #f #f #f #f #t #t #t)"⟩,
  ⟨"r4rstest-6.7-ci-b",
    "(list (string-ci<? \"a\" \"B\") (string-ci<? \"A\" \"b\") (string-ci<? \"a\" \"b\") (string-ci<?
  \"9\" \"0\") (string-ci<? \"A\" \"A\") (string-ci<? \"A\" \"a\") (string-ci>? \"A\" \"B\")
  (string-ci>? \"a\" \"B\"))", 0, "(#t #t #t #f #f #f #f #f)"⟩,
  ⟨"r4rstest-6.7-ci-c",
    "(list (string-ci>? \"A\" \"b\") (string-ci>? \"a\" \"b\") (string-ci>? \"9\" \"0\") (string-ci>?
  \"A\" \"A\") (string-ci>? \"A\" \"a\") (string-ci<=? \"A\" \"B\") (string-ci<=? \"a\" \"B\")
  (string-ci<=? \"A\" \"b\"))", 0, "(#f #f #t #f #f #t #t #t)"⟩,
  ⟨"r4rstest-6.7-ci-d",
    "(list (string-ci<=? \"a\" \"b\") (string-ci<=? \"9\" \"0\") (string-ci<=? \"A\" \"A\")
  (string-ci<=? \"A\" \"a\") (string-ci>=? \"A\" \"B\") (string-ci>=? \"a\" \"B\") (string-ci>=?
  \"A\" \"b\") (string-ci>=? \"a\" \"b\"))", 0, "(#t #f #t #t #f #f #f #f)"⟩,
  ⟨"r4rstest-6.7-ci-e",
    "(list (string-ci>=? \"9\" \"0\") (string-ci>=? \"A\" \"A\") (string-ci>=? \"A\" \"a\"))",
    0, "(#t #t #t)"⟩,
  ⟨"r4rstest-6.7-lists",
    "(list (string->list \"P l\") (string->list \"\") (list->string '(#\\1 #\\\\ #\\\"))
  (list->string '()))", 0, "((#\\P #\\space #\\l) () \"1\\\\\\\"\" \"\")"⟩,
  ⟨"r4rstest-6.8-a",
    "(list (vector? '#(0 (2 2 2 2) \"Anna\")) (vector 'a 'b 'c) (vector) (vector-length
  '#(0 (2 2 2 2) \"Anna\")) (vector-length '#()) (vector-ref '#(1 1 2 3 5 8 13 21) 5)
  (let ((vec (vector 0 '(2 2 2 2) \"Anna\"))) (vector-set! vec 1 '(\"Sue\" \"Sue\")) vec)
  (make-vector 0))", 0, "(#t #(a b c) #() 3 0 8 #(0 (\"Sue\" \"Sue\") \"Anna\") #())"⟩,
  ⟨"r4rstest-6.8-b",
    "(list (vector->list '#(dah dah didah)) (vector->list '#()) (list->vector '(dididit
  dah)) (list->vector '()))", 0, "((dah dah didah) () #(dididit dah) #())"⟩,
  ⟨"r4rstest-6.5.5-numerals",
    "(list (string->number \"+#.#\") (string->number \"-#.#\") (string->number \"#.#\")
  (string->number \"#i\") (string->number \"#e\") (string->number \"#\"))",
    0, "(#f #f #f #f #f #f)"⟩,
  ⟨"equal-structures-a",
    "(list (equal? (vector 1 (list 2 \"x\") (vector #\\a)) '#(1 (2 \"x\") #(#\\a))) (equal?
  (make-vector 5) (make-vector 5)) (equal? '#() '#()) (equal? \"\" \"\") (eqv? \"\" \"\")
  (equal? '(1 2) '(1 2 3)) (equal? \"abc\" \"abd\") (equal? '#(1 2) '#(1 3)))",
    0, "(#t #t #t #t #f #f #f #f)"⟩,
  ⟨"equal-structures-b",
    "(list (equal? 'a \"a\") (equal? '(1 . 2) '(1 . 3)) (equal? '#(1) '(1)))", 0, "(#f #f #f)"⟩,
  ⟨"equal-cycle-same", "(let ((c (list 1 2))) (set-cdr! (cdr c) c) (equal? c c))", 0, "#t"⟩,
  ⟨"equal-cycle-differ",
    "(let ((a (list 1 2)) (b (list 1 3)))
  (set-cdr! (cdr a) a) (set-cdr! (cdr b) b) (equal? a b))", 0, "#f"⟩,
  ⟨"equal-procedures",
    "(list (equal? car car) (equal? (lambda (x) x) (lambda (x) x)))", 0, "(#t #f)"⟩,
  ⟨"equal-arity", "(equal? 1)", 3, "wrong number of arguments"⟩,
  ⟨"member-assoc",
    "(list (member \"b\" '(\"a\" \"b\" \"c\")) (assoc \"b\" '((\"a\" . 1) (\"b\" . 2))) (member 5 '(1
  2))
  (assoc 9 '((1 2))) (member 1 '()) (assoc 1 '()) (member '#(1) (list '#(2) (vector
  1))))", 0, "((\"b\" \"c\") (\"b\" . 2) #f #f #f #f (#(1)))"⟩,
  ⟨"member-identity",
    "(let ((l (list (list 1) (list 2) (list 3))))
  (list (eq? (member (list 2) l) (cdr l)) (eq? (assoc 2 l) (cadr l))))", 0, "(#t #t)"⟩,
  ⟨"member-improper", "(member 1 '(1 . 2))", 3, "wrong type of argument"⟩,
  ⟨"assoc-non-pair", "(assoc 5 '((2 3) 5))", 3, "wrong type of argument"⟩,
  ⟨"member-circular",
    "(let ((l (list 1 2))) (set-cdr! (cdr l) l) (member 1 l))", 3, "wrong type of argument"⟩,
  ⟨"symbol-names",
    "(list (string->symbol \"Hello\") (string->symbol \"if\") (eq? (string->symbol \"car\")
  'car)
  (eq? (string->symbol \"CAR\") 'car) (symbol->string (string->symbol \"\")) (symbol?
  (string->symbol \"a b\")))", 0, "(Hello if #t #f \"\" #t)"⟩,
  ⟨"symbol-string-immutable", "(string-set! (symbol->string 'abc) 0 #\\z)", 3, "immutable object"⟩,
  ⟨"symbol-string-fresh",
    "(list (eqv? (symbol->string 'a) (symbol->string 'a)) (equal? (symbol->string 'a)
  (symbol->string 'a)))", 0, "(#f #t)"⟩,
  ⟨"symbol-string-type", "(symbol->string \"a\")", 3, "wrong type of argument"⟩,
  ⟨"string-symbol-type", "(string->symbol 'a)", 3, "wrong type of argument"⟩,
  ⟨"number-string-radixes",
    "(list (number->string 511 8) (number->string -255 2) (number->string 255 16)
  (number->string 1152921504606846975 16) (number->string -1152921504606846976 2)
  (number->string 7 10))",
    0, "(\"777\" \"-11111111\" \"ff\" \"fffffffffffffff\" \
    \"-1000000000000000000000000000000000000000000000000000000000000\" \"7\")"⟩,
  ⟨"number-string-fresh", "(let ((s (number->string 42))) (string-set! s 0 #\\x) s)", 0, "\"x2\""⟩,
  ⟨"number-string-type", "(number->string \"1\")", 3, "wrong type of argument"⟩,
  ⟨"number-string-radix", "(number->string 10 3)", 3, "wrong type of argument"⟩,
  ⟨"string-number-radixes",
    "(list (string->number \"#xff\") (string->number \"#e-17\") (string->number \"#b101\" 10)
  (string->number \"-0\") (string->number \"+17\") (string->number \"ff\" 16)
  (string->number \"#d10\" 16)
  (string->number \"1e\" 16) (string->number \"777\" 8) (string->number \"#X1F\")
  (string->number \"#e#x10\")
  (string->number \"#x#e10\"))", 0, "(255 -17 5 0 17 255 10 30 511 31 16 16)"⟩,
  ⟨"string-number-invalid",
    "(list (string->number \"1+\") (string->number \"#x\") (string->number \"1#5\")
  (string->number \"abc\") (string->number \"12\" 2) (string->number \"#x#x1\")
  (string->number \"#e#i1\")
  (string->number \"1/\") (string->number \"1e\") (string->number \"1..2\")
  (string->number \"+-1\")
  (string->number \"1@\") (string->number \" 1\") (string->number \"#q1\"))",
    0, "(#f #f #f #f #f #f #f #f #f #f #f #f #f #f)"⟩,
  ⟨"string-number-decimal", "(string->number \"1.5\")", 4, "number outside the profile"⟩,
  ⟨"string-number-ratio", "(string->number \"1/2\")", 4, "number outside the profile"⟩,
  ⟨"string-number-polar", "(string->number \"-2.5e-3@1\")", 4, "number outside the profile"⟩,
  ⟨"string-number-inexact", "(string->number \"#i5\")", 4, "number outside the profile"⟩,
  ⟨"string-number-imaginary", "(string->number \"+5i\")", 4, "number outside the profile"⟩,
  ⟨"string-number-range", "(string->number \"1152921504606846976\")", 4, "number out of range"⟩,
  ⟨"string-number-least",
    "(list (string->number \"-1152921504606846976\") (string->number
  \"#x-1000000000000000\"))", 0, "(-1152921504606846976 -1152921504606846976)"⟩,
  ⟨"string-number-type", "(string->number 'a)", 3, "wrong type of argument"⟩,
  ⟨"string-number-radix", "(string->number \"10\" 7)", 3, "wrong type of argument"⟩,
  ⟨"char-case-folding",
    "(list (char-ci<? #\\Z #\\_) (char<? #\\Z #\\_) (string-ci<? \"Z\" \"_\") (string<? \"Z\" \"_\")
  (char-ci=? #\\[ #\\{))", 0, "(#f #t #f #t #f)"⟩,
  ⟨"char-conversions",
    "(list (char->integer #\\A) (char->integer #\\space) (char->integer #\\newline)
  (integer->char 97)
  (char->integer (integer->char 127)) (char-upcase #\\1) (char-downcase #\\z))",
    0, "(65 32 10 #\\a 127 #\\1 #\\z)"⟩,
  ⟨"integer-char-range", "(integer->char 128)", 3, "wrong type of argument"⟩,
  ⟨"integer-char-negative", "(integer->char -1)", 3, "wrong type of argument"⟩,
  ⟨"char-type", "(char-upcase \"a\")", 3, "wrong type of argument"⟩,
  ⟨"char-compare-type", "(char<? #\\a 1)", 3, "wrong type of argument"⟩,
  ⟨"char-compare-arity", "(char=? #\\a #\\a #\\a)", 3, "wrong number of arguments"⟩,
  ⟨"make-string-fill",
    "(list (make-string 2) (string-length (make-string 0)) (make-string 3 #\\*))",
    0, "(\"  \" 0 \"***\")"⟩,
  ⟨"make-string-negative", "(make-string -1)", 3, "wrong type of argument"⟩,
  ⟨"make-string-fill-type", "(make-string 2 \"a\")", 3, "wrong type of argument"⟩,
  ⟨"string-literal-immutable", "(string-set! \"abc\" 0 #\\x)", 3, "immutable object"⟩,
  ⟨"string-quoted-immutable",
    "(let ((s (car '(\"abc\")))) (string-set! s 0 #\\x))", 3, "immutable object"⟩,
  ⟨"string-set-index-first", "(string-set! \"abc\" 5 #\\x)", 3, "index out of range"⟩,
  ⟨"string-ref-index", "(string-ref \"abc\" 3)", 3, "index out of range"⟩,
  ⟨"string-set-type", "(string-set! (make-string 2) 0 \"a\")", 3, "wrong type of argument"⟩,
  ⟨"substring-range", "(substring \"abc\" 2 1)", 3, "index out of range"⟩,
  ⟨"substring-fresh",
    "(let ((s (substring \"abc\" 0 3))) (string-set! s 0 #\\z) (list s (substring
  \"hello world\" 6 11)))", 0, "(\"zbc\" \"world\")"⟩,
  ⟨"string-append-fresh",
    "(let ((s (string-append \"ab\"))) (string-set! s 0 #\\z) s)", 0, "\"zb\""⟩,
  ⟨"string-append-type", "(string-append \"a\" 5)", 3, "wrong type of argument"⟩,
  ⟨"list-string-type", "(list->string '(#\\a 1))", 3, "wrong type of argument"⟩,
  ⟨"list-string-improper", "(list->string '(#\\a . #\\b))", 3, "wrong type of argument"⟩,
  ⟨"string-list-fresh",
    "(let ((l (string->list \"ab\"))) (set-car! l #\\z) (list->string l))", 0, "\"zb\""⟩,
  ⟨"string-chunks",
    "(let ((s (make-string 30 #\\a)))
  (string-set! s 24 #\\y) (string-set! s 29 #\\z)
  (list (string-ref s 23) (string-ref s 24) (substring s 22 30) (string-append s
  \"!\")))", 0, "(#\\a #\\y \"aayaaaaz\" \"aaaaaaaaaaaaaaaaaaaaaaaayaaaaz!\")"⟩,
  ⟨"string-compare-type", "(string<? \"a\" 'a)", 3, "wrong type of argument"⟩,
  ⟨"string-escapes",
    "(list (string-length \"a\\\"b\\\\c\") (string->list \"a\\\"b\"))", 0, "(5 (#\\a #\\\" #\\b))"⟩,
  ⟨"string-ref-arity", "(string-ref \"abc\")", 3, "wrong number of arguments"⟩,
  ⟨"make-vector-unspecified",
    "(list (make-vector 0) (make-vector 2) (vector-length (make-vector 7)))",
    0, "(#() #(#<unspecified> #<unspecified>) 7)"⟩,
  ⟨"make-vector-fill", "(make-vector 2 'hi)", 3, "wrong number of arguments"⟩,
  ⟨"make-vector-negative", "(make-vector -1)", 3, "wrong type of argument"⟩,
  ⟨"vector-literal-immutable", "(vector-set! '#(1 2 3) 0 'x)", 3, "immutable object"⟩,
  ⟨"vector-ref-index", "(vector-ref (vector 1 2) 2)", 3, "index out of range"⟩,
  ⟨"vector-set-index-first", "(vector-set! '#(1 2) 5 'x)", 3, "index out of range"⟩,
  ⟨"vector-chunks",
    "(let ((v (vector 1 2 3 4 5 6 7)))
  (vector-set! v 6 'x) (vector-set! v 3 'y) (list v (vector->list v) (vector-ref v
  6)))", 0, "(#(1 2 3 y 5 6 x) (1 2 3 y 5 6 x) x)"⟩,
  ⟨"vector-list-fresh",
    "(let ((v (vector 1 2))) (let ((l (vector->list v))) (set-car! l 9) (list v l)))",
    0, "(#(1 2) (9 2))"⟩,
  ⟨"vector-length-type", "(vector-length '(1 2))", 3, "wrong type of argument"⟩,
  ⟨"vector-ref-type", "(vector-ref '#(1 2) 'a)", 3, "wrong type of argument"⟩,
  ⟨"type-predicates-negative",
    "(list (char? 'a) (char? 65) (string? #\\a) (string? '(1)) (symbol? \"a\")
  (symbol? 1) (char? \"a\"))", 0, "(#f #f #f #f #f #f #f)"⟩,
  ⟨"char-case-predicates",
    "(list (char-upper-case? #\\A) (char-upper-case? #\\a) (char-upper-case? #\\Z)
  (char-lower-case? #\\a) (char-lower-case? #\\A) (char-lower-case? #\\z)
  (char-alphabetic? #\\[)
  (char-alphabetic? #\\`) (char-alphabetic? #\\@) (char-alphabetic? #\\{))",
    0, "(#t #f #t #t #f #t #f #f #f #f)"⟩,
  ⟨"char-whitespace-all",
    "(list (char-whitespace? (integer->char 9)) (char-whitespace? #\\newline)
  (char-whitespace? (integer->char 12)) (char-whitespace? (integer->char 13))
  (char-whitespace? (integer->char 11)) (char-whitespace? (integer->char 0)))",
    0, "(#t #t #t #t #f #f)"⟩,
  ⟨"char-case-changes",
    "(list (char-upcase #\\{) (char-upcase #\\`) (char-downcase #\\@) (char-downcase #\\[)
  (char-upcase #\\z) (char-downcase #\\Z))", 0, "(#\\{ #\\` #\\@ #\\[ #\\Z #\\z)"⟩,
  ⟨"ci-relations-folding",
    "(list (char-ci>? #\\_ #\\Z) (char-ci<=? #\\Z #\\_) (char-ci>=? #\\_ #\\Z) (string-ci>? \"_\"
  \"Z\")
  (string-ci<=? \"Z\" \"_\") (string-ci>=? \"_\" \"Z\"))", 0, "(#f #f #f #f #f #f)"⟩,
  ⟨"string-compare-lengths",
    "(list (string<? \"abc\" \"abd\") (string<? \"abd\" \"abc\") (string<? \"ab\" \"abc\")
  (string<? \"abc\" \"ab\") (string>? \"abc\" \"ab\") (string=? \"ab\" \"abc\") (string<=? \"abc\"
  \"abc\")
  (string>=? \"ab\" \"b\") (string-ci=? \"abC\" \"ABc\") (string-ci<? \"abc\" \"ABD\") (string<?
  \"\" \"a\")
  (string>? \"\" \"a\"))", 0, "(#t #f #t #f #t #f #t #f #t #t #t #f)"⟩,
  ⟨"string-compare-chunks",
    "(let ((a (make-string 30 #\\a)) (b (make-string 30 #\\a)))
  (string-set! b 27 #\\b)
  (list (string<? a b) (string=? a b) (string>? b a) (string=? a (make-string 30
  #\\a))
    (string<? a (make-string 31 #\\a)) (equal? a b)))", 0, "(#t #f #t #t #t #f)"⟩,
  ⟨"equal-lengths",
    "(list (equal? \"ab\" \"abc\") (equal? \"abc\" \"ab\") (equal? '#(1 2) '#(1 2 3))
  (equal? '#(1 2 3) '#(1 2)) (equal? '(1 2 3) '(1 2)))", 0, "(#f #f #f #f #f)"⟩,
  ⟨"string-ref-negative", "(string-ref \"abc\" -1)", 3, "index out of range"⟩,
  ⟨"vector-ref-negative", "(vector-ref (vector 1) -1)", 3, "index out of range"⟩,
  ⟨"string-set-at-length", "(string-set! (make-string 3) 3 #\\a)", 3, "index out of range"⟩,
  ⟨"vector-set-at-length", "(vector-set! (make-vector 2) 2 'x)", 3, "index out of range"⟩,
  ⟨"substring-past-end", "(substring \"abc\" 1 4)", 3, "index out of range"⟩,
  ⟨"substring-negative", "(substring \"abc\" -1 2)", 3, "index out of range"⟩,
  ⟨"string-set-type-first", "(string-set! \"abc\" 9 \"x\")", 3, "wrong type of argument"⟩,
  ⟨"vector-set-type-first", "(vector-set! '#(1 2) 'a 'x)", 3, "wrong type of argument"⟩,
  ⟨"assoc-non-pair-after-match", "(assoc 2 '((2 3) 5))", 3, "wrong type of argument"⟩,
  ⟨"assoc-improper", "(assoc 1 '((1 2) . 3))", 3, "wrong type of argument"⟩,
  ⟨"member-first-match",
    "(list (member 2 '(1 2 3 2 4)) (assoc 1 '((1 a) (1 b))))", 0, "((2 3 2 4) (1 a))"⟩,
  ⟨"string-results-distinct",
    "(let ((s (make-string 2 #\\a)))
  (let ((t (string-append s)) (u (substring s 0 2)))
    (string-set! s 0 #\\b)
    (list s t u (eqv? s t) (eqv? s u))))", 0, "(\"ba\" \"aa\" \"aa\" #f #f)"⟩,
  ⟨"empty-results-distinct",
    "(list (eqv? (make-string 0) (make-string 0)) (eqv? (string) (string))
  (eqv? (vector) (vector)) (eqv? (make-vector 0) (make-vector 0))
  (eqv? (number->string 1) (number->string 1)) (eqv? (list->string '())
  (list->string '())))", 0, "(#f #f #f #f #f #f)"⟩,
  ⟨"list-string-fresh",
    "(let ((l (list #\\a #\\b))) (let ((s (list->string l))) (string-set! s 0 #\\z) (list s
  l)))", 0, "(\"zb\" (#\\a #\\b))"⟩,
  ⟨"string-list-distinct",
    "(let ((s (make-string 2 #\\a))) (let ((l (string->list s))) (string-set! s 0 #\\b)
  (list s l)))", 0, "(\"ba\" (#\\a #\\a))"⟩,
  ⟨"make-vector-mutable",
    "(let ((v (make-vector 2))) (vector-set! v 1 'b) v)", 0, "#(#<unspecified> b)"⟩,
  ⟨"string-number-hash", "(string->number \"1#\")", 4, "number outside the profile"⟩,
  ⟨"string-number-i", "(string->number \"+i\")", 4, "number outside the profile"⟩,
  ⟨"string-number-marker", "(string->number \"1E2\")", 4, "number outside the profile"⟩,
  ⟨"substring-arity", "(substring \"abc\" 1)", 3, "wrong number of arguments"⟩,
  ⟨"number-string-arity", "(number->string 1 2 3)", 3, "wrong number of arguments"⟩,
  ⟨"char-integer-arity", "(char->integer)", 3, "wrong number of arguments"⟩,
  ⟨"string-char-type", "(string #\\a 1)", 3, "wrong type of argument"⟩,
  ⟨"string-ref-type", "(string-ref \"abc\" 'a)", 3, "wrong type of argument"⟩,
  ⟨"char-integer-type", "(char->integer \"a\")", 3, "wrong type of argument"⟩,
  ⟨"integer-char-type", "(integer->char #\\a)", 3, "wrong type of argument"⟩,
  ⟨"vector-list-type", "(vector->list \"ab\")", 3, "wrong type of argument"⟩,
  ⟨"char-class-type", "(char-alphabetic? 1)", 3, "wrong type of argument"⟩,
  ⟨"redefined-procedure", "(define string-length (lambda (s) 99)) (string-length \"abc\")", 0, "99"⟩
]

end Demos.Scheme.Corpus.Strings
