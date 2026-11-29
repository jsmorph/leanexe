module

public import Demos.Scheme.Corpus
public import Demos.Scheme.Semantics.Outcome
import all Init.Data.Nat.Fold
import all Init.Data.SInt.Float
import all Init.Data.UInt.BasicAux
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-! The reference semantics gives every program of the corpus its expected outcome, by the
kernel's evaluation of each run for at most 20,000 rules.  The kernel keeps every reduction of a
declaration until it finishes the declaration, so the check takes each list of the corpus in
chunks of ten programs, one declaration each, which keeps its memory near a tenth of a check of
the whole corpus.  Each family's section checks six chunks, sixty programs, and a family with more
programs adds chunks in its own section. -/

namespace Demos.Scheme.Semantics.CorpusCheck

open Demos.Scheme.Corpus Demos.Scheme.Semantics Numeric

/-- The reference semantics meets the case: its run ends within `n` rules with the expected
bytes. -/
def meets (n : Nat) (c : Case) : Bool := outcome fixnum n (bytes c.src) == some c.expected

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
/-- The cases `inexact-literal` and `decimal-literal` of the chunk each print a binary64 value
through `print64Ecma`, whose evaluation the kernel keeps until the declaration ends, so each half of
the chunk is a declaration of its own. -/
theorem chunk_3a : ((chunk Corpus.core 3).take 6).all (meets 20000) = true := by decide +kernel
theorem chunk_3b : ((chunk Corpus.core 3).drop 6).all (meets 20000) = true := by decide +kernel
theorem chunk_3 : (chunk Corpus.core 3).all (meets 20000) = true := by
  rw [← List.take_append_drop 6 (chunk Corpus.core 3), List.all_append, chunk_3a, chunk_3b]
  rfl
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

/-! ## Strings, characters, and symbols -/

set_option maxRecDepth 20000 in
theorem strings_cover : Corpus.Strings.all = (List.range 6).flatMap (chunk Corpus.Strings.all) :=
  rfl

theorem strings_0 : (chunk Corpus.Strings.all 0).all (meets 20000) = true := by decide +kernel
theorem strings_1 : (chunk Corpus.Strings.all 1).all (meets 20000) = true := by decide +kernel
theorem strings_2 : (chunk Corpus.Strings.all 2).all (meets 20000) = true := by decide +kernel
theorem strings_3 : (chunk Corpus.Strings.all 3).all (meets 20000) = true := by decide +kernel
theorem strings_4 : (chunk Corpus.Strings.all 4).all (meets 20000) = true := by decide +kernel
theorem strings_5 : (chunk Corpus.Strings.all 5).all (meets 20000) = true := by decide +kernel

theorem strings_outcomes : ∀ c ∈ Corpus.Strings.all, meets 20000 c = true :=
  meets_of_chunks _ 6 strings_cover fun k hk =>
    match k, hk with
    | 0, _ => strings_0
    | 1, _ => strings_1
    | 2, _ => strings_2
    | 3, _ => strings_3
    | 4, _ => strings_4
    | 5, _ => strings_5
    | _ + 6, h => by omega

/-! ## Floating point

The family's list has more than sixty programs, so its section checks eleven chunks. -/

set_option maxRecDepth 20000 in
theorem flonum_cover : Corpus.Flonum.all = (List.range 11).flatMap (chunk Corpus.Flonum.all) :=
  rfl

theorem flonum_0 : (chunk Corpus.Flonum.all 0).all (meets 20000) = true := by decide +kernel
theorem flonum_1 : (chunk Corpus.Flonum.all 1).all (meets 20000) = true := by decide +kernel
theorem flonum_2 : (chunk Corpus.Flonum.all 2).all (meets 20000) = true := by decide +kernel
theorem flonum_3 : (chunk Corpus.Flonum.all 3).all (meets 20000) = true := by decide +kernel
theorem flonum_4 : (chunk Corpus.Flonum.all 4).all (meets 20000) = true := by decide +kernel
theorem flonum_5 : (chunk Corpus.Flonum.all 5).all (meets 20000) = true := by decide +kernel
theorem flonum_6 : (chunk Corpus.Flonum.all 6).all (meets 20000) = true := by decide +kernel
theorem flonum_7 : (chunk Corpus.Flonum.all 7).all (meets 20000) = true := by decide +kernel
theorem flonum_8 : (chunk Corpus.Flonum.all 8).all (meets 20000) = true := by decide +kernel
theorem flonum_9 : (chunk Corpus.Flonum.all 9).all (meets 20000) = true := by decide +kernel
theorem flonum_10 : (chunk Corpus.Flonum.all 10).all (meets 20000) = true := by decide +kernel

theorem flonum_outcomes : ∀ c ∈ Corpus.Flonum.all, meets 20000 c = true :=
  meets_of_chunks _ 11 flonum_cover fun k hk =>
    match k, hk with
    | 0, _ => flonum_0
    | 1, _ => flonum_1
    | 2, _ => flonum_2
    | 3, _ => flonum_3
    | 4, _ => flonum_4
    | 5, _ => flonum_5
    | 6, _ => flonum_6
    | 7, _ => flonum_7
    | 8, _ => flonum_8
    | 9, _ => flonum_9
    | 10, _ => flonum_10
    | _ + 11, h => by omega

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
