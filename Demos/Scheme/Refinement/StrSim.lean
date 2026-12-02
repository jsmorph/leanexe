module

public import Demos.Scheme.Refinement.StrBuilds
public import Demos.Scheme.Refinement.StrEqual
public import Demos.Scheme.Refinement.StrReads
public import Demos.Scheme.Refinement.StrSymbols
public import Demos.Scheme.Refinement.StrVectors

@[expose] public section

/-! The strings family's hypothesis `PrimSim strCost isStrings` from the simulations of its
procedures in `StrChars.lean`, `StrReads.lean`, `StrBuilds.lean`, `StrVectors.lean`,
`StrEqual.lean`, and `StrSymbols.lean`.  The machine's `memberNext` reads the fields of its
argument `p` and of the car of the next pair without testing for pairs, where the reference reads
`.undefined`, so the body of `StrSim .memberNext` and of `StrSim .assocNext` fails for some
arguments that no program produces, and today's machine meets neither; `StrEqual.lean` proves
both under the conditions `MemberArgs` and `AssocArgs` (`StrSimOn`).  The hypothesis is therefore
stated given `StrSim` of those two procedures, which question 14 of the development journal
leaves to the user. -/

namespace Demos.Scheme.Refinement

/-- The strings family's hypothesis, given the simulations of `memberNext` and `assocNext` on
every argument. -/
theorem strings_sim_of_next (hm : StrSim .memberNext) (ha : StrSim .assocNext) :
    PrimSim strCost isStrings :=
  strings_sim_of fun op => by
    cases op with
    | equal => exact str_equal
    | member => exact str_member
    | assoc => exact str_assoc
    | isSymbol => exact str_isSymbol
    | symbolToString => exact str_symbolToString
    | stringToSymbol => exact str_stringToSymbol
    | numberToString => exact str_numberToString
    | stringToNumber => exact str_stringToNumber
    | isChar => exact str_isChar
    | isAlphabetic => exact str_isAlphabetic
    | isNumeric => exact str_isNumeric
    | isWhitespace => exact str_isWhitespace
    | isUpperCase => exact str_isUpperCase
    | isLowerCase => exact str_isLowerCase
    | charToInteger => exact str_charToInteger
    | integerToChar => exact str_integerToChar
    | charUpcase => exact str_charUpcase
    | charDowncase => exact str_charDowncase
    | charCompare ci r => exact str_charCompare ci r
    | isString => exact str_isString
    | stringLength => exact str_stringLength
    | stringToList => exact str_stringToList
    | listToString => exact str_listToString
    | makeString => exact str_makeString
    | string => exact str_string
    | stringRef => exact str_stringRef
    | stringSet => exact str_stringSet
    | substring => exact str_substring
    | stringCompare ci r => exact str_stringCompare ci r
    | stringAppend => exact str_stringAppend
    | makeVector => exact str_makeVector
    | vectorLength => exact str_vectorLength
    | vectorToList => exact str_vectorToList
    | vector => exact str_vector
    | vectorRef => exact str_vectorRef
    | vectorSet => exact str_vectorSet
    | equalNext => exact str_equalNext
    | memberNext => exact hm
    | assocNext => exact ha

end Demos.Scheme.Refinement
