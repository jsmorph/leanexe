module

public import Demos.Scheme.Refinement.StrBuilds
public import Demos.Scheme.Refinement.StrEqual
public import Demos.Scheme.Refinement.StrReads
public import Demos.Scheme.Refinement.StrSymbols
public import Demos.Scheme.Refinement.StrVectors

@[expose] public section

/-! The strings family's hypothesis `PrimSim strCost isStrings` from the simulations of its
procedures in `StrChars.lean`, `StrReads.lean`, `StrBuilds.lean`, `StrVectors.lean`,
`StrEqual.lean`, and `StrSymbols.lean`.  Each procedure meets `StrSim`, which covers every call
whose arity the procedure accepts, and `strings_sim_of` adds the error of arity for the other
calls. -/

namespace Demos.Scheme.Refinement

/-- The strings family's hypothesis. -/
theorem strings_sim : PrimSim strCost isStrings :=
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
    | memberNext => exact str_memberNext
    | assocNext => exact str_assocNext

end Demos.Scheme.Refinement
