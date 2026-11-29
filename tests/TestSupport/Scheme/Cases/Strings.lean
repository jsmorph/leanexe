module

public import Demos.Scheme.Semantics.Datum

@[expose] public section

/-! The case executable's programs of the family of strings, characters, and symbols and the
other milestone-4 data procedures (track B), which `TestSupport.Scheme.Cases.cases` runs after
those of milestones 1 and 2. -/

namespace TestSupport.Scheme.Cases.Strings

open Demos.Scheme.Semantics (bytes)

/-- Programs beyond the family's corpus that the case executable runs in the three modes and
compares with the reference semantics: strings, vectors, and lists longer than the corpus's, the
round trips of the numeric conversions in four radixes, the names of the table through
`string->symbol`, a continuation that re-enters a call of `string-set!`, and the numerals of
`string->number` one at a time, those of §7.1.1's syntax that the profile cannot represent and,
in two lists, those outside the syntax. -/
def programs : List String :=
  ["(letrec ((fill (lambda (s i)
  (if (= i (string-length s)) s
    (begin (string-set! s i (integer->char (+ 97 (remainder i 26))))
      (fill s (+ i 1)))))))
  (let ((s (fill (make-string 100) 0)))
    (list (string-length s) (substring s 20 30) (string->list (substring s 95 100))
      (string->symbol s) (string-append s s))))",
    "(let ((a (make-string 50 #\\x)) (b (make-string 50 #\\x)))
  (string-set! b 49 #\\y)
  (list (string<? a b) (string=? a b) (string-ci>? b a) (equal? a b)
    (string=? (string-append a \"z\") (string-append a \"z\")) (string<? a (substring b 0 49))))",
    "(letrec ((build (lambda (n acc)
  (if (= n 0) acc (build (- n 1) (cons (list n (vector n \"s\")) acc))))))
  (let ((a (build 200 '())) (b (build 200 '())))
    (list (equal? a b) (equal? (list->vector a) (list->vector b)) (equal? a (cdr b)))))",
    "(letrec ((build (lambda (n acc)
  (if (= n 0) acc (build (- n 1) (cons (list (number->string n) n) acc))))))
  (let ((l (build 300 '())))
    (list (assoc \"250\" l) (member (list \"299\" 299) l) (assoc \"301\" l))))",
    "(letrec ((check (lambda (n acc)
  (if (> n 1000) acc
    (check (+ n 37)
      (and acc (= n (string->number (number->string n 2) 2))
        (= (- n) (string->number (number->string (- n) 16) 16))
        (= n (string->number (number->string n 8) 8))
        (= n (string->number (number->string n)))))))))
  (check -1000 #t))",
    "(letrec ((fill (lambda (v i)
  (if (= i (vector-length v)) v (begin (vector-set! v i (* i i)) (fill v (+ i 1)))))))
  (let ((v (fill (make-vector 100) 0)))
    (list (vector-ref v 99)
      (equal? (vector->list v) (vector->list (list->vector (vector->list v))))
      (length (vector->list v)))))",
    "(list (eq? (string->symbol \"lambda\") 'lambda)
  (eq? (string->symbol \"call-with-current-continuation\") call/cc)
  (eq? (string->symbol \"call-with-current-continuation\") 'call-with-current-continuation)
  (eq? (string->symbol (make-string 40 #\\a)) (string->symbol (make-string 40 #\\a)))
  (symbol->string (string->symbol \"MiXeD\"))
  (eq? (string->symbol \"abcdefghijklmnopqrstuvwxyz0123456789\")
    'abcdefghijklmnopqrstuvwxyz0123456789)
  (string->symbol \"with space\"))",
    "(list (map char-upcase (string->list \"Hello, World 09!\"))
  (map char->integer (string->list \"az AZ\"))
  (apply string (map char-downcase (string->list \"MiXeD\")))
  (apply string-append (list \"a\" \"bc\" \"def\")))",
    "(let ((s (string #\\a #\\b #\\c)))
  (let ((k #f) (n 0))
    (let ((c (call/cc (lambda (c) (set! k c) #\\x))))
      (set! n (+ n 1))
      (string-set! s 0 c)
      (if (< n 3) (k (integer->char (+ 120 n))) (list s n)))))",
    "(list (string->number \"\") (string->number \"+\") (string->number \"-\") (string->number \".\")
  (string->number \"..\") (string->number \"e\") (string->number \"i\") (string->number \"1i\")
  (string->number \"3.3i\") (string->number \"1e\") (string->number \"1e+\")
  (string->number \"1e+i\") (string->number \"1.2.3\") (string->number \"1/2/3\")
  (string->number \"1/\") (string->number \"/2\") (string->number \"1/2e5\")
  (string->number \"#x1.5\") (string->number \"#b2\") (string->number \"#o8\")
  (string->number \"#xg\") (string->number \"1@\") (string->number \"@1\")
  (string->number \"1@2@3\") (string->number \"1+\") (string->number \"1+2\")
  (string->number \"1+2i3\") (string->number \"+-1\") (string->number \"--1\")
  (string->number \"1#5\") (string->number \"1#e\") (string->number \"#e\")
  (string->number \"#x\") (string->number \"#x#x1\") (string->number \"#e#e1\")
  (string->number \"#i#e1\") (string->number \"#q1\") (string->number \" 1\")
  (string->number \"1 \") (string->number \"1.5f\") (string->number \"1e5.5\")
  (string->number \"#d1e\") (string->number \"1+i+i\") (string->number \"+i+i\")
  (string->number \"ii\") (string->number \"1ei\") (string->number \"1/2i\")
  (string->number \"#\") (string->number \"#x#\") (string->number \"1#.5\")
  (string->number \"1.#5\") (string->number \"#1\") (string->number \"1e5e5\")
  (string->number \"1@+i\") (string->number \"1/#\"))",
    "(list (string->number \"e5\" 16) (string->number \"1.5\" 16) (string->number \"1e5\" 16) (string->number \"-ff\" 16) (string->number \"#d99\" 16))",
    "(string->number \"1.\")",
    "(string->number \".5\")",
    "(string->number \"1.5e10\")",
    "(string->number \"1e-5\")",
    "(string->number \"1#\")",
    "(string->number \"1#.\")",
    "(string->number \"1#.#\")",
    "(string->number \"1.5#\")",
    "(string->number \"#e1.5\")",
    "(string->number \"1/2\")",
    "(string->number \"1#/2#\")",
    "(string->number \"+i\")",
    "(string->number \"-i\")",
    "(string->number \"1+i\")",
    "(string->number \"1-2i\")",
    "(string->number \"+3i\")",
    "(string->number \"1.5+2.5i\")",
    "(string->number \"1@2\")",
    "(string->number \"1@-2.5\")",
    "(string->number \"-1e5@+3\")",
    "(string->number \"#x1/f\")",
    "(string->number \"#x+i\")",
    "(string->number \"#b1/1\")",
    "(string->number \"#o7@-7\")",
    "(string->number \"1s2\")",
    "(string->number \"1f2\")",
    "(string->number \"1d2\")",
    "(string->number \"1l2\")",
    "(string->number \"1E5\")",
    "(string->number \"1D-2\")",
    "(string->number \"+.5\")",
    "(string->number \"-.5e-5\")",
    "(string->number \"#i1\")",
    "(string->number \"#i#x10\")",
    "(string->number \"#x#i10\")",
    "(string->number \"1e+5\")",
    "(string->number \"+1e+5i\")",
    "(string->number \"+1/2i\")",
    "(string->number \"#x10000000000000000\")",
    "(string->number \"-1152921504606846977\")",
    "(list (string->number \"1/2\" 16) )",
    "(string->number \"+i\" 16)",
    "(string->number \"1.5\" 16)"]

/-- Programs whose outcomes depend on the arena, the output buffer, or the fuel, with the export's
arguments, `cap`, `outCap`, and `fuel`, and the expected bytes: `equal?` of two circular lists,
which the reference semantics never ends, out of space and out of fuel, a string, a vector, and a
list larger than the arena, and a string whose text fits the output buffer exactly or not. -/
def resourceCases : List (String × UInt64 × UInt64 × UInt64 × List UInt8) :=
  [("(let ((a (list 1 2)) (b (list 1 2)))
  (set-cdr! (cdr a) a) (set-cdr! (cdr b) b) (equal? a b))",
      4096, 64, 100000000, [5]),
    ("(let ((a (list 1 2)) (b (list 1 2)))
  (set-cdr! (cdr a) a) (set-cdr! (cdr b) b) (equal? a b))",
      16777216, 64, 100000, [6]),
    ("(make-string 100000000)",
      4096, 64, 100000, [5]),
    ("(make-vector 100000000)",
      4096, 64, 100000, [5]),
    ("(string->list (make-string 10000))",
      4096, 64, 100000, [5]),
    ("(make-string 70 #\\a)",
      4096, 64, 100000, [7]),
    ("(make-string 61 #\\a)",
      4096, 64, 100000, 0 :: bytes "\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"")]

end TestSupport.Scheme.Cases.Strings
