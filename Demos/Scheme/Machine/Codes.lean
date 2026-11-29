module

public import Demos.Scheme.Semantics.Datum

@[expose] public section

/-! The codes of the executable interpreter's keywords, standard procedures, and fixed texts, and
the entries of its table of names.  An entry of the table is six words: a code, a length in bytes,
and the bytes packed eight to a word, the lowest byte first, so a name has at most 32 bytes.  The
code of a keyword is its position in §2.1's list, from 1; that of a standard procedure is its
machine code; and a text has code 0, or 1000 when its irritant is a keyword, 1001 when it is a
symbol, and 1002 when it is an offset.  `entries` defines the table, and `Names.names` is its
literal.

The procedures of tracks B, C, and D form three families, each with a range of codes, entries of
the table, and a module that `primArity` and `applyPrim` reach for the codes of its range: strings,
characters, and symbols and the other milestone-4 data procedures in
`Demos/Scheme/Machine/Strings.lean`, binary64 floating point in `Float.lean`, and ports, input, and
output in `Ports.lean`.  After the texts of milestones 1 and 2, each family has a block of entries
for its texts, which keep their indices when another family adds entries, and after the blocks
come the names of the families' procedures, in the order of the families.  The free entries of a
block have code 0 and length 0, and `tableEntry` skips every entry of code 0, so a program reaches
a code of a family only through a name that the family's list of names holds. -/

namespace Demos.Scheme.Machine

open Demos.Scheme.Semantics (bytes)

/-- The keywords of §2.1, in the order of their codes from 1. -/
def keywordList : List String :=
  ["=>", "and", "begin", "case", "cond", "define", "delay", "do", "else", "if", "lambda", "let",
    "let*", "letrec", "or", "quasiquote", "quote", "set!", "unquote", "unquote-splicing"]

def KW_ARROW : UInt64 := 1
def KW_AND : UInt64 := 2
def KW_BEGIN : UInt64 := 3
def KW_CASE : UInt64 := 4
def KW_COND : UInt64 := 5
def KW_DEFINE : UInt64 := 6
def KW_DELAY : UInt64 := 7
def KW_DO : UInt64 := 8
def KW_ELSE : UInt64 := 9
def KW_IF : UInt64 := 10
def KW_LAMBDA : UInt64 := 11
def KW_LET : UInt64 := 12
def KW_LETSTAR : UInt64 := 13
def KW_LETREC : UInt64 := 14
def KW_OR : UInt64 := 15
def KW_QUASIQUOTE : UInt64 := 16
def KW_QUOTE : UInt64 := 17
def KW_SET : UInt64 := 18
def KW_UNQUOTE : UInt64 := 19
def KW_UNQUOTE_SPLICING : UInt64 := 20

/-! The codes of the standard procedures.  A composition of `car`s and `cdr`s has the code
`256 + p`, where `p` is 1 followed by the bits of its letters from left to right, 1 for `a`, so the
lowest bit names the operation that applies first. -/

def P_NOT : UInt64 := 64
def P_ISBOOLEAN : UInt64 := 65
def P_EQ : UInt64 := 66
def P_EQV : UInt64 := 67
def P_ISPAIR : UInt64 := 68
def P_CONS : UInt64 := 69
def P_CAR : UInt64 := 70
def P_CDR : UInt64 := 71
def P_SETCAR : UInt64 := 72
def P_SETCDR : UInt64 := 73
def P_ISNULL : UInt64 := 74
def P_ISLIST : UInt64 := 75
def P_LIST : UInt64 := 76
def P_LENGTH : UInt64 := 77
def P_APPEND : UInt64 := 78
def P_REVERSE : UInt64 := 79
def P_LISTREF : UInt64 := 80
def P_MEMQ : UInt64 := 81
def P_MEMV : UInt64 := 82
def P_ASSQ : UInt64 := 83
def P_ASSV : UInt64 := 84
def P_ISPROCEDURE : UInt64 := 85
def P_APPLY : UInt64 := 86
def P_MAP : UInt64 := 87
def P_FOREACH : UInt64 := 88
def P_CALLCC : UInt64 := 89
def P_ISVECTOR : UInt64 := 90
def P_LISTTOVECTOR : UInt64 := 91

/-- The numeric procedures have the codes from `P_NUM`, in the order of
`Demos.Scheme.Semantics.Numeric.Op`'s constructors. -/
def P_NUM : UInt64 := 100
def N_ISNUMBER : UInt64 := 100
def N_ISCOMPLEX : UInt64 := 101
def N_ISREAL : UInt64 := 102
def N_ISRATIONAL : UInt64 := 103
def N_ISINTEGER : UInt64 := 104
def N_ISEXACT : UInt64 := 105
def N_ISINEXACT : UInt64 := 106
def N_EQ : UInt64 := 107
def N_LT : UInt64 := 108
def N_GT : UInt64 := 109
def N_LE : UInt64 := 110
def N_GE : UInt64 := 111
def N_ISZERO : UInt64 := 112
def N_ISPOSITIVE : UInt64 := 113
def N_ISNEGATIVE : UInt64 := 114
def N_ISODD : UInt64 := 115
def N_ISEVEN : UInt64 := 116
def N_MAX : UInt64 := 117
def N_MIN : UInt64 := 118
def N_ADD : UInt64 := 119
def N_MUL : UInt64 := 120
def N_SUB : UInt64 := 121
def N_DIV : UInt64 := 122
def N_ABS : UInt64 := 123
def N_QUOTIENT : UInt64 := 124
def N_REMAINDER : UInt64 := 125
def N_MODULO : UInt64 := 126
def N_GCD : UInt64 := 127
def N_LCM : UInt64 := 128
def N_FLOOR : UInt64 := 129
def N_CEILING : UInt64 := 130
def N_TRUNCATE : UInt64 := 131
def N_ROUND : UInt64 := 132
def P_CXR : UInt64 := 256

/-- The first codes of the families' ranges, and the end of the last range. -/
def P_STRINGS : UInt64 := 288
def P_FLONUM : UInt64 := 384
def P_PORTS : UInt64 := 512
def P_FAMILIES_END : UInt64 := 576

/-! The codes of the strings family, from `P_STRINGS`.  A comparison of characters has the code
`S_CHARCMP + 5 ci + r` and one of strings `S_STRINGCMP + 5 ci + r`, where `ci` is 1 when it
ignores case and `r` is 0 to 4 for `=`, `<`, `>`, `<=`, and `>=`.  `S_EQUALNEXT`,
`S_MEMBERNEXT`, and `S_ASSOCNEXT` have no names: they continue `equal?`, `member`, and `assoc`. -/

def S_EQUAL : UInt64 := 288
def S_MEMBER : UInt64 := 289
def S_ASSOC : UInt64 := 290
def S_ISSYMBOL : UInt64 := 291
def S_SYMBOLTOSTRING : UInt64 := 292
def S_STRINGTOSYMBOL : UInt64 := 293
def S_NUMBERTOSTRING : UInt64 := 294
def S_STRINGTONUMBER : UInt64 := 295
def S_ISCHAR : UInt64 := 296
def S_ISALPHABETIC : UInt64 := 297
def S_ISNUMERIC : UInt64 := 298
def S_ISWHITESPACE : UInt64 := 299
def S_ISUPPERCASE : UInt64 := 300
def S_ISLOWERCASE : UInt64 := 301
def S_CHARTOINTEGER : UInt64 := 302
def S_INTEGERTOCHAR : UInt64 := 303
def S_CHARUPCASE : UInt64 := 304
def S_CHARDOWNCASE : UInt64 := 305
def S_CHARCMP : UInt64 := 306
def S_ISSTRING : UInt64 := 316
def S_STRINGLENGTH : UInt64 := 317
def S_STRINGTOLIST : UInt64 := 318
def S_LISTTOSTRING : UInt64 := 319
def S_MAKESTRING : UInt64 := 320
def S_STRING : UInt64 := 321
def S_STRINGREF : UInt64 := 322
def S_STRINGSET : UInt64 := 323
def S_SUBSTRING : UInt64 := 324
def S_STRINGCMP : UInt64 := 325
def S_STRINGAPPEND : UInt64 := 335
def S_MAKEVECTOR : UInt64 := 336
def S_VECTORLENGTH : UInt64 := 337
def S_VECTORTOLIST : UInt64 := 338
def S_VECTOR : UInt64 := 339
def S_VECTORREF : UInt64 := 340
def S_VECTORSET : UInt64 := 341
def S_EQUALNEXT : UInt64 := 380
def S_MEMBERNEXT : UInt64 := 381
def S_ASSOCNEXT : UInt64 := 382

/-- The codes of the ports family, in the order of `Demos.Scheme.Semantics.Ports.Op`'s
constructors. -/
def O_WRITE : UInt64 := 512
def O_DISPLAY : UInt64 := 513
def O_WRITECHAR : UInt64 := 514
def O_NEWLINE : UInt64 := 515
def O_READ : UInt64 := 516
def O_READCHAR : UInt64 := 517
def O_PEEKCHAR : UInt64 := 518
def O_ISEOF : UInt64 := 519

/-- The names of the standard procedures and their codes. -/
def primList : List (String × UInt64) :=
  [("not", P_NOT), ("boolean?", P_ISBOOLEAN), ("eq?", P_EQ), ("eqv?", P_EQV),
    ("pair?", P_ISPAIR), ("cons", P_CONS), ("car", P_CAR), ("cdr", P_CDR),
    ("set-car!", P_SETCAR), ("set-cdr!", P_SETCDR), ("null?", P_ISNULL), ("list?", P_ISLIST),
    ("list", P_LIST), ("length", P_LENGTH), ("append", P_APPEND), ("reverse", P_REVERSE),
    ("list-ref", P_LISTREF), ("memq", P_MEMQ), ("memv", P_MEMV), ("assq", P_ASSQ),
    ("assv", P_ASSV), ("procedure?", P_ISPROCEDURE), ("apply", P_APPLY), ("map", P_MAP),
    ("for-each", P_FOREACH), ("call-with-current-continuation", P_CALLCC),
    ("call/cc", P_CALLCC), ("vector?", P_ISVECTOR), ("list->vector", P_LISTTOVECTOR),
    ("number?", N_ISNUMBER), ("complex?", N_ISCOMPLEX), ("real?", N_ISREAL),
    ("rational?", N_ISRATIONAL), ("integer?", N_ISINTEGER), ("exact?", N_ISEXACT),
    ("inexact?", N_ISINEXACT), ("=", N_EQ), ("<", N_LT), (">", N_GT), ("<=", N_LE),
    (">=", N_GE), ("zero?", N_ISZERO), ("positive?", N_ISPOSITIVE),
    ("negative?", N_ISNEGATIVE), ("odd?", N_ISODD), ("even?", N_ISEVEN), ("max", N_MAX),
    ("min", N_MIN), ("+", N_ADD), ("*", N_MUL), ("-", N_SUB), ("/", N_DIV), ("abs", N_ABS),
    ("quotient", N_QUOTIENT), ("remainder", N_REMAINDER), ("modulo", N_MODULO),
    ("gcd", N_GCD), ("lcm", N_LCM), ("floor", N_FLOOR), ("ceiling", N_CEILING),
    ("truncate", N_TRUNCATE), ("round", N_ROUND)] ++
  ([2, 3, 4].flatMap fun n => (List.range (2 ^ n)).map fun bits =>
    let p := 2 ^ n + bits
    let letters := (List.range n).reverse.map fun i => if (bits >>> i) % 2 == 1 then 'a' else 'd'
    (String.ofList ('c' :: letters ++ ['r']), P_CXR + p.toUInt64))

/-! The fixed texts.  The code of a text gives the kind of its irritant. -/

def T_NONE : UInt64 := 0
def T_KEYWORD : UInt64 := 1000
def T_SYMBOL : UInt64 := 1001
def T_OFFSET : UInt64 := 1002

/-- The fixed texts, with the codes of their irritants, in the order of their entries after the
keywords and the procedures. -/
def textList : List (String × UInt64) :=
  [("incomplete datum", T_OFFSET), ("unexpected )", T_OFFSET), ("misplaced dot", T_OFFSET),
    ("bad # syntax", T_OFFSET), ("unknown character name", T_OFFSET), ("invalid token", T_OFFSET),
    ("invalid byte", T_OFFSET), ("bad string escape", T_OFFSET),
    ("empty combination", T_NONE), ("vector as expression", T_NONE),
    ("improper combination", T_NONE), ("keyword as variable: ", T_KEYWORD),
    ("bad form: ", T_KEYWORD), ("unsupported form: ", T_KEYWORD),
    ("duplicate variable: ", T_SYMBOL), ("duplicate case datum", T_NONE),
    ("definition in expression context", T_NONE), ("misplaced keyword: ", T_KEYWORD),
    ("bad quasiquote template", T_NONE),
    ("unbound variable: ", T_SYMBOL), ("undefined variable", T_NONE),
    ("not a procedure", T_NONE), ("wrong number of arguments", T_NONE),
    ("wrong type of argument", T_NONE), ("immutable object", T_NONE),
    ("division by zero", T_NONE), ("index out of range", T_NONE),
    ("number out of range", T_NONE), ("non-integer result", T_NONE),
    ("number outside the profile", T_NONE),
    ("#<unspecified>", T_NONE), ("#<procedure>", T_NONE), ("#<undefined>", T_NONE),
    ("#\\space", T_NONE), ("#\\newline", T_NONE), (" at ", T_NONE)]

/-- The entry indices of the texts, in the order of `textList`. -/
def M_INCOMPLETE : UInt64 := 110
def M_CLOSE : UInt64 := 111
def M_DOT : UInt64 := 112
def M_HASH : UInt64 := 113
def M_CHARNAME : UInt64 := 114
def M_TOKEN : UInt64 := 115
def M_BYTE : UInt64 := 116
def M_STRING : UInt64 := 117
def M_EMPTY : UInt64 := 118
def M_VECTOR : UInt64 := 119
def M_IMPROPER : UInt64 := 120
def M_KEYWORD : UInt64 := 121
def M_BADFORM : UInt64 := 122
def M_UNSUPPORTED : UInt64 := 123
def M_DUPLICATE : UInt64 := 124
def M_DUPDATUM : UInt64 := 125
def M_DEFINITION : UInt64 := 126
def M_MISPLACED : UInt64 := 127
def M_TEMPLATE : UInt64 := 128
def M_UNBOUND : UInt64 := 129
def M_UNDEFINED : UInt64 := 130
def M_NOTPROC : UInt64 := 131
def M_ARITY : UInt64 := 132
def M_TYPE : UInt64 := 133
def M_IMMUTABLE : UInt64 := 134
def M_DIVZERO : UInt64 := 135
def M_INDEX : UInt64 := 136
def M_RANGE : UInt64 := 137
def M_NOTINT : UInt64 := 138
def M_NUMBER : UInt64 := 139
def M_T_UNSPEC : UInt64 := 140
def M_T_PROC : UInt64 := 141
def M_T_UNDEF : UInt64 := 142
def M_T_SPACE : UInt64 := 143
def M_T_NEWLINE : UInt64 := 144
def M_T_AT : UInt64 := 145

/-- The entry index of the first text. -/
def textBase : Nat := keywordList.length + primList.length

/-! The families' texts and names, each with the code of its irritant or its procedure. -/

/-- The texts of the strings family, at most 4. -/
def stringsTexts : List (String × UInt64) := []

/-- The texts of the floating-point family, at most 8. -/
def flonumTexts : List (String × UInt64) := []

/-- The texts of the ports family, at most 12: the written form of the end-of-file object and the
failures of a host's write and read. -/
def portsTexts : List (String × UInt64) :=
  [("#<eof>", T_NONE), ("output failure", T_NONE), ("input failure", T_NONE)]

/-- The names of the comparisons of one kind, from the code `base`, in the order of the codes. -/
def compareList (pre : String) (base : UInt64) : List (String × UInt64) :=
  (["=?", "<?", ">?", "<=?", ">=?"].zip (List.range 5)).map fun (n, r) =>
    (pre ++ n, base + r.toUInt64)

/-- The names of the strings family's procedures. -/
def stringsNames : List (String × UInt64) :=
  [("equal?", S_EQUAL), ("member", S_MEMBER), ("assoc", S_ASSOC), ("symbol?", S_ISSYMBOL),
    ("symbol->string", S_SYMBOLTOSTRING), ("string->symbol", S_STRINGTOSYMBOL),
    ("number->string", S_NUMBERTOSTRING), ("string->number", S_STRINGTONUMBER),
    ("char?", S_ISCHAR), ("char-alphabetic?", S_ISALPHABETIC), ("char-numeric?", S_ISNUMERIC),
    ("char-whitespace?", S_ISWHITESPACE), ("char-upper-case?", S_ISUPPERCASE),
    ("char-lower-case?", S_ISLOWERCASE), ("char->integer", S_CHARTOINTEGER),
    ("integer->char", S_INTEGERTOCHAR), ("char-upcase", S_CHARUPCASE),
    ("char-downcase", S_CHARDOWNCASE)] ++
  compareList "char" S_CHARCMP ++ compareList "char-ci" (S_CHARCMP + 5) ++
  [("string?", S_ISSTRING), ("string-length", S_STRINGLENGTH), ("string->list", S_STRINGTOLIST),
    ("list->string", S_LISTTOSTRING), ("make-string", S_MAKESTRING), ("string", S_STRING),
    ("string-ref", S_STRINGREF), ("string-set!", S_STRINGSET), ("substring", S_SUBSTRING)] ++
  compareList "string" S_STRINGCMP ++ compareList "string-ci" (S_STRINGCMP + 5) ++
  [("string-append", S_STRINGAPPEND), ("make-vector", S_MAKEVECTOR),
    ("vector-length", S_VECTORLENGTH), ("vector->list", S_VECTORTOLIST), ("vector", S_VECTOR),
    ("vector-ref", S_VECTORREF), ("vector-set!", S_VECTORSET)]

/-- The names of the floating-point family's procedures. -/
def flonumNames : List (String × UInt64) := []

/-- The names of the ports family's procedures. -/
def portsNames : List (String × UInt64) :=
  [("write", O_WRITE), ("display", O_DISPLAY), ("write-char", O_WRITECHAR),
    ("newline", O_NEWLINE), ("read", O_READ), ("read-char", O_READCHAR),
    ("peek-char", O_PEEKCHAR), ("eof-object?", O_ISEOF)]

/-- The entry indices of the first entries of the families' blocks of texts, and of the first name
of a family's procedure. -/
def STRINGS_TEXT : UInt64 := 146
def FLONUM_TEXT : UInt64 := 150
def PORTS_TEXT : UInt64 := 158
def FAMILY_NAMES : UInt64 := 170

/-- The entry indices of the ports family's texts, in the order of `portsTexts`. -/
def M_T_EOF : UInt64 := 158
def M_WRITEFAIL : UInt64 := 159
def M_READFAIL : UInt64 := 160

/-- A block of `size` entries: the texts `own`, then free entries. -/
def textBlock (size : Nat) (own : List (String × UInt64)) : List (UInt64 × String) :=
  own.map (fun (s, c) => (c, s)) ++ List.replicate (size - own.length) (0, "")

/-- The word of the bytes from position `8 j` of `s`, the lowest byte first. -/
def packWord (s : List UInt8) (j : Nat) : UInt64 :=
  ((s.drop (8 * j)).take 8).foldr (fun b w => (w <<< 8) ||| b.toUInt64) 0

/-- The six words of an entry. -/
def entryWords (code : UInt64) (s : String) : List UInt64 :=
  let b := bytes s
  [code, b.length.toUInt64, packWord b 0, packWord b 1, packWord b 2, packWord b 3]

/-- The entries of the table: the keywords, the procedures, the texts, the families' blocks of
texts, and the names of the families' procedures. -/
def entries : List (UInt64 × String) :=
  ((List.range keywordList.length).zip keywordList).map (fun (i, s) => ((i + 1).toUInt64, s)) ++
    primList.map (fun (s, c) => (c, s)) ++ textList.map (fun (s, c) => (c, s)) ++
    textBlock 4 stringsTexts ++ textBlock 8 flonumTexts ++ textBlock 12 portsTexts ++
    stringsNames.map (fun (s, c) => (c, s)) ++
    flonumNames.map (fun (s, c) => (c, s)) ++
    portsNames.map (fun (s, c) => (c, s))

/-- The words of the table. -/
def tableWords : List UInt64 := entries.flatMap fun (c, s) => entryWords c s

/-- The entry index of a text. -/
def textIndex (s : String) : UInt64 := (textBase + (textList.findIdx? (·.1 == s)).getD 0).toUInt64

end Demos.Scheme.Machine
