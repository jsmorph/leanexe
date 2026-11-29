#!/bin/sh
# usage: tests/scheme/runner.sh DIR BATCH... -- REPL...
# Runs the acceptance cases of the Scheme interpreter's sessions in the empty directory DIR, with
# the batch command BATCH, to which the case appends a program's file, and the interactive command
# REPL, and compares the standard output, the standard error, the exit status, and the files with
# their expected values.  The native runner is `.lake/build/bin/scheme-run` and `... --repl`; the
# Wasmtime host is `build/tools/leanexe-wasmtime-host scheme build/verified/scheme.wasm batch` and
# `... repl`.
set -u
dir=$1
shift
batch=""
while [ "$#" -gt 0 ] && [ "$1" != "--" ]; do batch="$batch $1"; shift; done
shift
repl="$*"
cd "$dir" || exit 2
failures=0

# check NAME STATUS: compares out, err, and the exit status STATUS with the files NAME.out and
# NAME.err that the case wrote.
check() {
  if ! cmp -s out "$1.out" || ! cmp -s err "$1.err" || [ "$status" != "$2" ]; then
    failures=$((failures + 1))
    printf 'scheme runner: case %s fails with status %s\n' "$1" "$status" >&2
    printf '  output: '; od -c out | head -5 >&2
    printf '  error: '; cat err >&2
  fi
}

# case NAME STATUS INPUT PROGRAM: runs PROGRAM as a batch session with the console input INPUT.
case_batch() {
  printf '%s' "$4" > "$1.scm"
  printf '%s' "$3" | $batch "$1.scm" > out 2> err
  status=$?
  check "$1" "$2"
}

printf 'ABBC' > abbc.out; : > abbc.err
case_batch abbc 0 "" '(define k #f)
(define visited #f)
(display "A")
(call/cc (lambda (c) (set! k c)))
(display "B")
(if visited (display "C") (begin (set! visited #t) (k #f)))'

printf 'A' > letter
printf 'A' > escape.out; : > escape.err
case_batch escape 0 "" '(display (let ((p (call/cc
           (lambda (out)
             (call-with-input-file "letter" (lambda (in) (out in)))))))
  (let ((c (read-char p)))
    (close-input-port p)
    c)))'

printf '(define sq (lambda (x) (* x x)))' > defs.scm
printf 'b9' > load.out; : > load.err
case_batch load 0 "ab" '(read-char) (load "defs.scm") (write-char (read-char)) (display (sq 3))'

printf '(1 "two")\n' > files.out; : > files.err
case_batch files 0 "" '(call-with-output-file "written" (lambda (p) (write (list 1 "two") p)))
(write (call-with-input-file "written" read)) (newline)'
printf '(1 "two")' > written.expected
if ! cmp -s written written.expected; then
  failures=$((failures + 1)); echo "scheme runner: the file written differs" >&2
fi

printf 'x' > readback.out; : > readback.err
case_batch readback 0 "" '(define o (open-output-file "rb")) (write (quote x) o)
(display (call-with-input-file "rb" read))'

printf 'A\nxxy' > ab.out; : > ab.err
printf 'xy' > b
case_batch ab 0 "" '(define a (open-input-file "letter")) (define b (open-input-file "b"))
(write-char (read-char a)) (close-input-port a) (newline) (write-char (peek-char b)) (write-char (read-char b))
(write-char (read-char b))'

: > missing.out
printf 'scheme: error: cannot open file at line 2, column 1\n' > missing.err
case_batch missing 3 "" '(display "")
(open-input-file "no-such-file")'

printf 'scheme: read error: incomplete datum at 3 at line 1, column 4\n' > incomplete.err
: > incomplete.out
case_batch incomplete 1 "" '(1 '

# The prompt precedes each read of the console that follows the end of a form, so input that one
# read delivers whole gives one prompt for its forms.
printf '> #<unspecified>\n5\n10\n20\n> \n' > session.out; : > session.err
printf '(define k #f)\n(+ 1 (call/cc (lambda (c) (set! k c) 4)))\n(+ 100 (k 9))\n(k 19)\n' |
  $repl > out 2> err
status=$?
check session 0

printf '> error: wrong type of argument at line 1, column 1\n3\n> \n' > errors.out; : > errors.err
printf "(car '())\n(+ 1 2)\n" | $repl > out 2> err
status=$?
check errors 0

if [ "$failures" -ne 0 ]; then
  printf 'scheme runner: %s cases fail\n' "$failures" >&2
  exit 1
fi
echo "scheme runner: every case passes"
