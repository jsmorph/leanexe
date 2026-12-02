module

public import Demos.Scheme.Corpus
public import Demos.Scheme.Semantics.Console

@[expose] public section

/-! The reference semantics gives every program of the corpus its expected outcome, by the
kernel's evaluation of each run for at most 20,000 rules.  The kernel keeps every reduction of a
declaration until it finishes the declaration, so the check takes each list of the corpus in
chunks of ten programs, one declaration each, which keeps its memory near a tenth of a check of
the whole corpus.  Each family's section checks six chunks, sixty programs, and a family with more
programs adds chunks in its own section. -/

namespace Demos.Scheme.Semantics.CorpusCheck

open Demos.Scheme.Corpus Demos.Scheme.Semantics Numeric

/-- The reference semantics meets the case: its run with an empty console input ends within `n`
rules with the expected bytes, the output before the text. -/
def meets (n : Nat) (c : Case) : Bool :=
  Console.outcome fixnum n [] (bytes c.src) == some c.expected

/-- The `k`-th chunk of ten programs of the list `l`. -/
def chunk (l : List Case) (k : Nat) : List Case := (l.drop (10 * k)).take 10

/-- The reference semantics meets every case of a list that its first `n` chunks cover when it
meets every case of each chunk. -/
theorem meets_of_chunks (l : List Case) (n : Nat)
    (cover : l = (List.range n).flatMap (chunk l))
    (h : ∀ k < n, (chunk l k).all (meets 20000) = true) : ∀ c ∈ l, meets 20000 c = true := by
  intro c hc
  rw [cover, List.mem_flatMap] at hc
  obtain ⟨k, hk, hc⟩ := hc
  exact List.all_eq_true.mp (h k (List.mem_range.mp hk)) c hc

/-! ## Milestones 1 and 2 -/

set_option maxRecDepth 20000 in
theorem chunks_cover : Corpus.core = (List.range 11).flatMap (chunk Corpus.core) := rfl

theorem chunk_0 : (chunk Corpus.core 0).all (meets 20000) = true := by decide +kernel
theorem chunk_1 : (chunk Corpus.core 1).all (meets 20000) = true := by decide +kernel
theorem chunk_2 : (chunk Corpus.core 2).all (meets 20000) = true := by decide +kernel
theorem chunk_3 : (chunk Corpus.core 3).all (meets 20000) = true := by decide +kernel
theorem chunk_4 : (chunk Corpus.core 4).all (meets 20000) = true := by decide +kernel
theorem chunk_5 : (chunk Corpus.core 5).all (meets 20000) = true := by decide +kernel
theorem chunk_6 : (chunk Corpus.core 6).all (meets 20000) = true := by decide +kernel
theorem chunk_7 : (chunk Corpus.core 7).all (meets 20000) = true := by decide +kernel
theorem chunk_8 : (chunk Corpus.core 8).all (meets 20000) = true := by decide +kernel
theorem chunk_9 : (chunk Corpus.core 9).all (meets 20000) = true := by decide +kernel
theorem chunk_10 : (chunk Corpus.core 10).all (meets 20000) = true := by decide +kernel

theorem core_outcomes : ∀ c ∈ Corpus.core, meets 20000 c = true :=
  meets_of_chunks _ 11 chunks_cover fun k hk =>
    match k, hk with
    | 0, _ => chunk_0
    | 1, _ => chunk_1
    | 2, _ => chunk_2
    | 3, _ => chunk_3
    | 4, _ => chunk_4
    | 5, _ => chunk_5
    | 6, _ => chunk_6
    | 7, _ => chunk_7
    | 8, _ => chunk_8
    | 9, _ => chunk_9
    | 10, _ => chunk_10
    | _ + 11, h => by omega

/-! ## Strings, characters, and symbols

The family's programs are longer than those of milestones 1 and 2, and many list the results of
eight calls or more, so a chunk of ten of them needs several times the kernel's memory of a chunk of
`core`.  The section checks each of the family's programs in a declaration of its own. -/

/-- The `k`-th group of `n` programs of the list `l`. -/
def group (n : Nat) (l : List Case) (k : Nat) : List Case := (l.drop (n * k)).take n

/-- The reference semantics meets every case of a list that its first `m` groups of `n` programs
cover when it meets every case of each group. -/
theorem meets_of_groups (n : Nat) (l : List Case) (m : Nat)
    (cover : l = (List.range m).flatMap (group n l))
    (h : ∀ k < m, (group n l k).all (meets 20000) = true) : ∀ c ∈ l, meets 20000 c = true := by
  intro c hc
  rw [cover, List.mem_flatMap] at hc
  obtain ⟨k, hk, hc⟩ := hc
  exact List.all_eq_true.mp (h k (List.mem_range.mp hk)) c hc

set_option maxRecDepth 20000 in
theorem strings_cover :
    Corpus.Strings.all = (List.range 149).flatMap (group 1 Corpus.Strings.all) := rfl

theorem strings_0 : (group 1 Corpus.Strings.all 0).all (meets 20000) = true := by
  decide +kernel
theorem strings_1 : (group 1 Corpus.Strings.all 1).all (meets 20000) = true := by
  decide +kernel
theorem strings_2 : (group 1 Corpus.Strings.all 2).all (meets 20000) = true := by
  decide +kernel
theorem strings_3 : (group 1 Corpus.Strings.all 3).all (meets 20000) = true := by
  decide +kernel
theorem strings_4 : (group 1 Corpus.Strings.all 4).all (meets 20000) = true := by
  decide +kernel
theorem strings_5 : (group 1 Corpus.Strings.all 5).all (meets 20000) = true := by
  decide +kernel
theorem strings_6 : (group 1 Corpus.Strings.all 6).all (meets 20000) = true := by
  decide +kernel
theorem strings_7 : (group 1 Corpus.Strings.all 7).all (meets 20000) = true := by
  decide +kernel
theorem strings_8 : (group 1 Corpus.Strings.all 8).all (meets 20000) = true := by
  decide +kernel
theorem strings_9 : (group 1 Corpus.Strings.all 9).all (meets 20000) = true := by
  decide +kernel
theorem strings_10 : (group 1 Corpus.Strings.all 10).all (meets 20000) = true := by
  decide +kernel
theorem strings_11 : (group 1 Corpus.Strings.all 11).all (meets 20000) = true := by
  decide +kernel
theorem strings_12 : (group 1 Corpus.Strings.all 12).all (meets 20000) = true := by
  decide +kernel
theorem strings_13 : (group 1 Corpus.Strings.all 13).all (meets 20000) = true := by
  decide +kernel
theorem strings_14 : (group 1 Corpus.Strings.all 14).all (meets 20000) = true := by
  decide +kernel
theorem strings_15 : (group 1 Corpus.Strings.all 15).all (meets 20000) = true := by
  decide +kernel
theorem strings_16 : (group 1 Corpus.Strings.all 16).all (meets 20000) = true := by
  decide +kernel
theorem strings_17 : (group 1 Corpus.Strings.all 17).all (meets 20000) = true := by
  decide +kernel
theorem strings_18 : (group 1 Corpus.Strings.all 18).all (meets 20000) = true := by
  decide +kernel
theorem strings_19 : (group 1 Corpus.Strings.all 19).all (meets 20000) = true := by
  decide +kernel
theorem strings_20 : (group 1 Corpus.Strings.all 20).all (meets 20000) = true := by
  decide +kernel
theorem strings_21 : (group 1 Corpus.Strings.all 21).all (meets 20000) = true := by
  decide +kernel
theorem strings_22 : (group 1 Corpus.Strings.all 22).all (meets 20000) = true := by
  decide +kernel
theorem strings_23 : (group 1 Corpus.Strings.all 23).all (meets 20000) = true := by
  decide +kernel
theorem strings_24 : (group 1 Corpus.Strings.all 24).all (meets 20000) = true := by
  decide +kernel
theorem strings_25 : (group 1 Corpus.Strings.all 25).all (meets 20000) = true := by
  decide +kernel
theorem strings_26 : (group 1 Corpus.Strings.all 26).all (meets 20000) = true := by
  decide +kernel
theorem strings_27 : (group 1 Corpus.Strings.all 27).all (meets 20000) = true := by
  decide +kernel
theorem strings_28 : (group 1 Corpus.Strings.all 28).all (meets 20000) = true := by
  decide +kernel
theorem strings_29 : (group 1 Corpus.Strings.all 29).all (meets 20000) = true := by
  decide +kernel
theorem strings_30 : (group 1 Corpus.Strings.all 30).all (meets 20000) = true := by
  decide +kernel
theorem strings_31 : (group 1 Corpus.Strings.all 31).all (meets 20000) = true := by
  decide +kernel
theorem strings_32 : (group 1 Corpus.Strings.all 32).all (meets 20000) = true := by
  decide +kernel
theorem strings_33 : (group 1 Corpus.Strings.all 33).all (meets 20000) = true := by
  decide +kernel
theorem strings_34 : (group 1 Corpus.Strings.all 34).all (meets 20000) = true := by
  decide +kernel
theorem strings_35 : (group 1 Corpus.Strings.all 35).all (meets 20000) = true := by
  decide +kernel
theorem strings_36 : (group 1 Corpus.Strings.all 36).all (meets 20000) = true := by
  decide +kernel
theorem strings_37 : (group 1 Corpus.Strings.all 37).all (meets 20000) = true := by
  decide +kernel
theorem strings_38 : (group 1 Corpus.Strings.all 38).all (meets 20000) = true := by
  decide +kernel
theorem strings_39 : (group 1 Corpus.Strings.all 39).all (meets 20000) = true := by
  decide +kernel
theorem strings_40 : (group 1 Corpus.Strings.all 40).all (meets 20000) = true := by
  decide +kernel
theorem strings_41 : (group 1 Corpus.Strings.all 41).all (meets 20000) = true := by
  decide +kernel
theorem strings_42 : (group 1 Corpus.Strings.all 42).all (meets 20000) = true := by
  decide +kernel
theorem strings_43 : (group 1 Corpus.Strings.all 43).all (meets 20000) = true := by
  decide +kernel
theorem strings_44 : (group 1 Corpus.Strings.all 44).all (meets 20000) = true := by
  decide +kernel
theorem strings_45 : (group 1 Corpus.Strings.all 45).all (meets 20000) = true := by
  decide +kernel
theorem strings_46 : (group 1 Corpus.Strings.all 46).all (meets 20000) = true := by
  decide +kernel
theorem strings_47 : (group 1 Corpus.Strings.all 47).all (meets 20000) = true := by
  decide +kernel
theorem strings_48 : (group 1 Corpus.Strings.all 48).all (meets 20000) = true := by
  decide +kernel
theorem strings_49 : (group 1 Corpus.Strings.all 49).all (meets 20000) = true := by
  decide +kernel
theorem strings_50 : (group 1 Corpus.Strings.all 50).all (meets 20000) = true := by
  decide +kernel
theorem strings_51 : (group 1 Corpus.Strings.all 51).all (meets 20000) = true := by
  decide +kernel
theorem strings_52 : (group 1 Corpus.Strings.all 52).all (meets 20000) = true := by
  decide +kernel
theorem strings_53 : (group 1 Corpus.Strings.all 53).all (meets 20000) = true := by
  decide +kernel
theorem strings_54 : (group 1 Corpus.Strings.all 54).all (meets 20000) = true := by
  decide +kernel
theorem strings_55 : (group 1 Corpus.Strings.all 55).all (meets 20000) = true := by
  decide +kernel
theorem strings_56 : (group 1 Corpus.Strings.all 56).all (meets 20000) = true := by
  decide +kernel
theorem strings_57 : (group 1 Corpus.Strings.all 57).all (meets 20000) = true := by
  decide +kernel
theorem strings_58 : (group 1 Corpus.Strings.all 58).all (meets 20000) = true := by
  decide +kernel
theorem strings_59 : (group 1 Corpus.Strings.all 59).all (meets 20000) = true := by
  decide +kernel
theorem strings_60 : (group 1 Corpus.Strings.all 60).all (meets 20000) = true := by
  decide +kernel
theorem strings_61 : (group 1 Corpus.Strings.all 61).all (meets 20000) = true := by
  decide +kernel
theorem strings_62 : (group 1 Corpus.Strings.all 62).all (meets 20000) = true := by
  decide +kernel
theorem strings_63 : (group 1 Corpus.Strings.all 63).all (meets 20000) = true := by
  decide +kernel
theorem strings_64 : (group 1 Corpus.Strings.all 64).all (meets 20000) = true := by
  decide +kernel
theorem strings_65 : (group 1 Corpus.Strings.all 65).all (meets 20000) = true := by
  decide +kernel
theorem strings_66 : (group 1 Corpus.Strings.all 66).all (meets 20000) = true := by
  decide +kernel
theorem strings_67 : (group 1 Corpus.Strings.all 67).all (meets 20000) = true := by
  decide +kernel
theorem strings_68 : (group 1 Corpus.Strings.all 68).all (meets 20000) = true := by
  decide +kernel
theorem strings_69 : (group 1 Corpus.Strings.all 69).all (meets 20000) = true := by
  decide +kernel
theorem strings_70 : (group 1 Corpus.Strings.all 70).all (meets 20000) = true := by
  decide +kernel
theorem strings_71 : (group 1 Corpus.Strings.all 71).all (meets 20000) = true := by
  decide +kernel
theorem strings_72 : (group 1 Corpus.Strings.all 72).all (meets 20000) = true := by
  decide +kernel
theorem strings_73 : (group 1 Corpus.Strings.all 73).all (meets 20000) = true := by
  decide +kernel
theorem strings_74 : (group 1 Corpus.Strings.all 74).all (meets 20000) = true := by
  decide +kernel
theorem strings_75 : (group 1 Corpus.Strings.all 75).all (meets 20000) = true := by
  decide +kernel
theorem strings_76 : (group 1 Corpus.Strings.all 76).all (meets 20000) = true := by
  decide +kernel
theorem strings_77 : (group 1 Corpus.Strings.all 77).all (meets 20000) = true := by
  decide +kernel
theorem strings_78 : (group 1 Corpus.Strings.all 78).all (meets 20000) = true := by
  decide +kernel
theorem strings_79 : (group 1 Corpus.Strings.all 79).all (meets 20000) = true := by
  decide +kernel
theorem strings_80 : (group 1 Corpus.Strings.all 80).all (meets 20000) = true := by
  decide +kernel
theorem strings_81 : (group 1 Corpus.Strings.all 81).all (meets 20000) = true := by
  decide +kernel
theorem strings_82 : (group 1 Corpus.Strings.all 82).all (meets 20000) = true := by
  decide +kernel
theorem strings_83 : (group 1 Corpus.Strings.all 83).all (meets 20000) = true := by
  decide +kernel
theorem strings_84 : (group 1 Corpus.Strings.all 84).all (meets 20000) = true := by
  decide +kernel
theorem strings_85 : (group 1 Corpus.Strings.all 85).all (meets 20000) = true := by
  decide +kernel
theorem strings_86 : (group 1 Corpus.Strings.all 86).all (meets 20000) = true := by
  decide +kernel
theorem strings_87 : (group 1 Corpus.Strings.all 87).all (meets 20000) = true := by
  decide +kernel
theorem strings_88 : (group 1 Corpus.Strings.all 88).all (meets 20000) = true := by
  decide +kernel
theorem strings_89 : (group 1 Corpus.Strings.all 89).all (meets 20000) = true := by
  decide +kernel
theorem strings_90 : (group 1 Corpus.Strings.all 90).all (meets 20000) = true := by
  decide +kernel
theorem strings_91 : (group 1 Corpus.Strings.all 91).all (meets 20000) = true := by
  decide +kernel
theorem strings_92 : (group 1 Corpus.Strings.all 92).all (meets 20000) = true := by
  decide +kernel
theorem strings_93 : (group 1 Corpus.Strings.all 93).all (meets 20000) = true := by
  decide +kernel
theorem strings_94 : (group 1 Corpus.Strings.all 94).all (meets 20000) = true := by
  decide +kernel
theorem strings_95 : (group 1 Corpus.Strings.all 95).all (meets 20000) = true := by
  decide +kernel
theorem strings_96 : (group 1 Corpus.Strings.all 96).all (meets 20000) = true := by
  decide +kernel
theorem strings_97 : (group 1 Corpus.Strings.all 97).all (meets 20000) = true := by
  decide +kernel
theorem strings_98 : (group 1 Corpus.Strings.all 98).all (meets 20000) = true := by
  decide +kernel
theorem strings_99 : (group 1 Corpus.Strings.all 99).all (meets 20000) = true := by
  decide +kernel
theorem strings_100 : (group 1 Corpus.Strings.all 100).all (meets 20000) = true := by
  decide +kernel
theorem strings_101 : (group 1 Corpus.Strings.all 101).all (meets 20000) = true := by
  decide +kernel
theorem strings_102 : (group 1 Corpus.Strings.all 102).all (meets 20000) = true := by
  decide +kernel
theorem strings_103 : (group 1 Corpus.Strings.all 103).all (meets 20000) = true := by
  decide +kernel
theorem strings_104 : (group 1 Corpus.Strings.all 104).all (meets 20000) = true := by
  decide +kernel
theorem strings_105 : (group 1 Corpus.Strings.all 105).all (meets 20000) = true := by
  decide +kernel
theorem strings_106 : (group 1 Corpus.Strings.all 106).all (meets 20000) = true := by
  decide +kernel
theorem strings_107 : (group 1 Corpus.Strings.all 107).all (meets 20000) = true := by
  decide +kernel
theorem strings_108 : (group 1 Corpus.Strings.all 108).all (meets 20000) = true := by
  decide +kernel
theorem strings_109 : (group 1 Corpus.Strings.all 109).all (meets 20000) = true := by
  decide +kernel
theorem strings_110 : (group 1 Corpus.Strings.all 110).all (meets 20000) = true := by
  decide +kernel
theorem strings_111 : (group 1 Corpus.Strings.all 111).all (meets 20000) = true := by
  decide +kernel
theorem strings_112 : (group 1 Corpus.Strings.all 112).all (meets 20000) = true := by
  decide +kernel
theorem strings_113 : (group 1 Corpus.Strings.all 113).all (meets 20000) = true := by
  decide +kernel
theorem strings_114 : (group 1 Corpus.Strings.all 114).all (meets 20000) = true := by
  decide +kernel
theorem strings_115 : (group 1 Corpus.Strings.all 115).all (meets 20000) = true := by
  decide +kernel
theorem strings_116 : (group 1 Corpus.Strings.all 116).all (meets 20000) = true := by
  decide +kernel
theorem strings_117 : (group 1 Corpus.Strings.all 117).all (meets 20000) = true := by
  decide +kernel
theorem strings_118 : (group 1 Corpus.Strings.all 118).all (meets 20000) = true := by
  decide +kernel
theorem strings_119 : (group 1 Corpus.Strings.all 119).all (meets 20000) = true := by
  decide +kernel
theorem strings_120 : (group 1 Corpus.Strings.all 120).all (meets 20000) = true := by
  decide +kernel
theorem strings_121 : (group 1 Corpus.Strings.all 121).all (meets 20000) = true := by
  decide +kernel
theorem strings_122 : (group 1 Corpus.Strings.all 122).all (meets 20000) = true := by
  decide +kernel
theorem strings_123 : (group 1 Corpus.Strings.all 123).all (meets 20000) = true := by
  decide +kernel
theorem strings_124 : (group 1 Corpus.Strings.all 124).all (meets 20000) = true := by
  decide +kernel
theorem strings_125 : (group 1 Corpus.Strings.all 125).all (meets 20000) = true := by
  decide +kernel
theorem strings_126 : (group 1 Corpus.Strings.all 126).all (meets 20000) = true := by
  decide +kernel
theorem strings_127 : (group 1 Corpus.Strings.all 127).all (meets 20000) = true := by
  decide +kernel
theorem strings_128 : (group 1 Corpus.Strings.all 128).all (meets 20000) = true := by
  decide +kernel
theorem strings_129 : (group 1 Corpus.Strings.all 129).all (meets 20000) = true := by
  decide +kernel
theorem strings_130 : (group 1 Corpus.Strings.all 130).all (meets 20000) = true := by
  decide +kernel
theorem strings_131 : (group 1 Corpus.Strings.all 131).all (meets 20000) = true := by
  decide +kernel
theorem strings_132 : (group 1 Corpus.Strings.all 132).all (meets 20000) = true := by
  decide +kernel
theorem strings_133 : (group 1 Corpus.Strings.all 133).all (meets 20000) = true := by
  decide +kernel
theorem strings_134 : (group 1 Corpus.Strings.all 134).all (meets 20000) = true := by
  decide +kernel
theorem strings_135 : (group 1 Corpus.Strings.all 135).all (meets 20000) = true := by
  decide +kernel
theorem strings_136 : (group 1 Corpus.Strings.all 136).all (meets 20000) = true := by
  decide +kernel
theorem strings_137 : (group 1 Corpus.Strings.all 137).all (meets 20000) = true := by
  decide +kernel
theorem strings_138 : (group 1 Corpus.Strings.all 138).all (meets 20000) = true := by
  decide +kernel
theorem strings_139 : (group 1 Corpus.Strings.all 139).all (meets 20000) = true := by
  decide +kernel
theorem strings_140 : (group 1 Corpus.Strings.all 140).all (meets 20000) = true := by
  decide +kernel
theorem strings_141 : (group 1 Corpus.Strings.all 141).all (meets 20000) = true := by
  decide +kernel
theorem strings_142 : (group 1 Corpus.Strings.all 142).all (meets 20000) = true := by
  decide +kernel
theorem strings_143 : (group 1 Corpus.Strings.all 143).all (meets 20000) = true := by
  decide +kernel
theorem strings_144 : (group 1 Corpus.Strings.all 144).all (meets 20000) = true := by
  decide +kernel
theorem strings_145 : (group 1 Corpus.Strings.all 145).all (meets 20000) = true := by
  decide +kernel
theorem strings_146 : (group 1 Corpus.Strings.all 146).all (meets 20000) = true := by
  decide +kernel
theorem strings_147 : (group 1 Corpus.Strings.all 147).all (meets 20000) = true := by
  decide +kernel
theorem strings_148 : (group 1 Corpus.Strings.all 148).all (meets 20000) = true := by
  decide +kernel

theorem strings_outcomes : ∀ c ∈ Corpus.Strings.all, meets 20000 c = true :=
  meets_of_groups 1 _ 149 strings_cover fun k hk =>
    match k, hk with
    | 0, _ => strings_0
    | 1, _ => strings_1
    | 2, _ => strings_2
    | 3, _ => strings_3
    | 4, _ => strings_4
    | 5, _ => strings_5
    | 6, _ => strings_6
    | 7, _ => strings_7
    | 8, _ => strings_8
    | 9, _ => strings_9
    | 10, _ => strings_10
    | 11, _ => strings_11
    | 12, _ => strings_12
    | 13, _ => strings_13
    | 14, _ => strings_14
    | 15, _ => strings_15
    | 16, _ => strings_16
    | 17, _ => strings_17
    | 18, _ => strings_18
    | 19, _ => strings_19
    | 20, _ => strings_20
    | 21, _ => strings_21
    | 22, _ => strings_22
    | 23, _ => strings_23
    | 24, _ => strings_24
    | 25, _ => strings_25
    | 26, _ => strings_26
    | 27, _ => strings_27
    | 28, _ => strings_28
    | 29, _ => strings_29
    | 30, _ => strings_30
    | 31, _ => strings_31
    | 32, _ => strings_32
    | 33, _ => strings_33
    | 34, _ => strings_34
    | 35, _ => strings_35
    | 36, _ => strings_36
    | 37, _ => strings_37
    | 38, _ => strings_38
    | 39, _ => strings_39
    | 40, _ => strings_40
    | 41, _ => strings_41
    | 42, _ => strings_42
    | 43, _ => strings_43
    | 44, _ => strings_44
    | 45, _ => strings_45
    | 46, _ => strings_46
    | 47, _ => strings_47
    | 48, _ => strings_48
    | 49, _ => strings_49
    | 50, _ => strings_50
    | 51, _ => strings_51
    | 52, _ => strings_52
    | 53, _ => strings_53
    | 54, _ => strings_54
    | 55, _ => strings_55
    | 56, _ => strings_56
    | 57, _ => strings_57
    | 58, _ => strings_58
    | 59, _ => strings_59
    | 60, _ => strings_60
    | 61, _ => strings_61
    | 62, _ => strings_62
    | 63, _ => strings_63
    | 64, _ => strings_64
    | 65, _ => strings_65
    | 66, _ => strings_66
    | 67, _ => strings_67
    | 68, _ => strings_68
    | 69, _ => strings_69
    | 70, _ => strings_70
    | 71, _ => strings_71
    | 72, _ => strings_72
    | 73, _ => strings_73
    | 74, _ => strings_74
    | 75, _ => strings_75
    | 76, _ => strings_76
    | 77, _ => strings_77
    | 78, _ => strings_78
    | 79, _ => strings_79
    | 80, _ => strings_80
    | 81, _ => strings_81
    | 82, _ => strings_82
    | 83, _ => strings_83
    | 84, _ => strings_84
    | 85, _ => strings_85
    | 86, _ => strings_86
    | 87, _ => strings_87
    | 88, _ => strings_88
    | 89, _ => strings_89
    | 90, _ => strings_90
    | 91, _ => strings_91
    | 92, _ => strings_92
    | 93, _ => strings_93
    | 94, _ => strings_94
    | 95, _ => strings_95
    | 96, _ => strings_96
    | 97, _ => strings_97
    | 98, _ => strings_98
    | 99, _ => strings_99
    | 100, _ => strings_100
    | 101, _ => strings_101
    | 102, _ => strings_102
    | 103, _ => strings_103
    | 104, _ => strings_104
    | 105, _ => strings_105
    | 106, _ => strings_106
    | 107, _ => strings_107
    | 108, _ => strings_108
    | 109, _ => strings_109
    | 110, _ => strings_110
    | 111, _ => strings_111
    | 112, _ => strings_112
    | 113, _ => strings_113
    | 114, _ => strings_114
    | 115, _ => strings_115
    | 116, _ => strings_116
    | 117, _ => strings_117
    | 118, _ => strings_118
    | 119, _ => strings_119
    | 120, _ => strings_120
    | 121, _ => strings_121
    | 122, _ => strings_122
    | 123, _ => strings_123
    | 124, _ => strings_124
    | 125, _ => strings_125
    | 126, _ => strings_126
    | 127, _ => strings_127
    | 128, _ => strings_128
    | 129, _ => strings_129
    | 130, _ => strings_130
    | 131, _ => strings_131
    | 132, _ => strings_132
    | 133, _ => strings_133
    | 134, _ => strings_134
    | 135, _ => strings_135
    | 136, _ => strings_136
    | 137, _ => strings_137
    | 138, _ => strings_138
    | 139, _ => strings_139
    | 140, _ => strings_140
    | 141, _ => strings_141
    | 142, _ => strings_142
    | 143, _ => strings_143
    | 144, _ => strings_144
    | 145, _ => strings_145
    | 146, _ => strings_146
    | 147, _ => strings_147
    | 148, _ => strings_148
    | _ + 149, h => by omega

/-! ## Floating point -/

set_option maxRecDepth 20000 in
theorem flonum_cover : Corpus.Flonum.all = (List.range 6).flatMap (chunk Corpus.Flonum.all) :=
  rfl

theorem flonum_0 : (chunk Corpus.Flonum.all 0).all (meets 20000) = true := by decide +kernel
theorem flonum_1 : (chunk Corpus.Flonum.all 1).all (meets 20000) = true := by decide +kernel
theorem flonum_2 : (chunk Corpus.Flonum.all 2).all (meets 20000) = true := by decide +kernel
theorem flonum_3 : (chunk Corpus.Flonum.all 3).all (meets 20000) = true := by decide +kernel
theorem flonum_4 : (chunk Corpus.Flonum.all 4).all (meets 20000) = true := by decide +kernel
theorem flonum_5 : (chunk Corpus.Flonum.all 5).all (meets 20000) = true := by decide +kernel

theorem flonum_outcomes : ∀ c ∈ Corpus.Flonum.all, meets 20000 c = true :=
  meets_of_chunks _ 6 flonum_cover fun k hk =>
    match k, hk with
    | 0, _ => flonum_0
    | 1, _ => flonum_1
    | 2, _ => flonum_2
    | 3, _ => flonum_3
    | 4, _ => flonum_4
    | 5, _ => flonum_5
    | _ + 6, h => by omega

/-! ## Ports, input, and output -/

set_option maxRecDepth 20000 in
theorem ports_cover : Corpus.Ports.all = (List.range 6).flatMap (chunk Corpus.Ports.all) := rfl

theorem ports_0 : (chunk Corpus.Ports.all 0).all (meets 20000) = true := by decide +kernel
theorem ports_1 : (chunk Corpus.Ports.all 1).all (meets 20000) = true := by decide +kernel
theorem ports_2 : (chunk Corpus.Ports.all 2).all (meets 20000) = true := by decide +kernel
theorem ports_3 : (chunk Corpus.Ports.all 3).all (meets 20000) = true := by decide +kernel
theorem ports_4 : (chunk Corpus.Ports.all 4).all (meets 20000) = true := by decide +kernel
theorem ports_5 : (chunk Corpus.Ports.all 5).all (meets 20000) = true := by decide +kernel

theorem ports_outcomes : ∀ c ∈ Corpus.Ports.all, meets 20000 c = true :=
  meets_of_chunks _ 6 ports_cover fun k hk =>
    match k, hk with
    | 0, _ => ports_0
    | 1, _ => ports_1
    | 2, _ => ports_2
    | 3, _ => ports_3
    | 4, _ => ports_4
    | 5, _ => ports_5
    | _ + 6, h => by omega

/-! ## The whole corpus -/

theorem corpus_outcomes : ∀ c ∈ Corpus.all, meets 20000 c = true := by
  intro c hc
  simp only [Corpus.all, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact core_outcomes c hc
  · exact strings_outcomes c hc
  · exact flonum_outcomes c hc
  · exact ports_outcomes c hc

#print axioms corpus_outcomes

end Demos.Scheme.Semantics.CorpusCheck
