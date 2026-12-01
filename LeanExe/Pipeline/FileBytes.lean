module

public import Lean
public import LeanExe.Encoding.RoundTrip
public import LeanExe.Encoding.Completeness.Writes

@[expose] public section

/-! `binary_file% "path"` elaborates to the bytes of the file at `path`, relative to the
directory of the source file, as a `ByteArray` term.  Lean's `include_str` reads a text
file the same way.  `encode_eq_of_toList` states that a module's encoding is such a file
from a comparison of byte lists, which the kernel decides, since it reads an array element
by recursion on the list that represents the array, and `encode_eq_of_encoding` and
`encode_eq_of_encoding_eq` from the literal bytes that `verified_compile` states.  `file_theorems` states the theorems of a file module with
these lemmas and `decode_eq_of_file`: the file holds a module's encoding, and it decodes to the
module. -/

open Lean Elab Term

syntax (name := binaryFile) "binary_file% " str : term

@[term_elab binaryFile] meta def elabBinaryFile : TermElab := fun stx _ => do
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let some dir := (System.FilePath.mk (← readThe Core.Context).fileName).parent
    | throwError "cannot compute the directory of the source file"
  let bytes ← IO.FS.readBinFile (dir / path)
  return mkApp (mkConst ``ByteArray.mk) (toExpr bytes.data)

namespace LeanExe.Pipeline

theorem encode_eq_of_toList {m : Wasm.Module} {file : ByteArray}
    (h : (Wasm.Encoding.encode m).toOption.map (·.data.toList) = some file.data.toList) :
    Wasm.Encoding.encode m = .ok file := by
  cases hEncode : Wasm.Encoding.encode m with
  | error _ => simp [hEncode, Except.toOption] at h
  | ok bytes =>
    simp only [hEncode, Except.toOption, Option.map_some, Option.some.injEq] at h
    rw [ByteArray.ext (Array.toList_inj.mp h)]

/-- A module's encoding is the file when the literal bytes `L` of `encode m`, which
`verified_compile` states as `p.encoded`, equal the file's bytes.  The kernel compares two lists of
literal bytes with `List.beq`, whose recursive call is in tail position, without evaluating the
encoder. -/
theorem encode_eq_of_encoding {m : Wasm.Module} {L : List UInt8} {file : ByteArray}
    (h : Wasm.Encoding.encode m = .ok ⟨L.toArray⟩) (hf : (L == file.data.toList) = true) :
    Wasm.Encoding.encode m = .ok file := by
  have hL : L = file.data.toList := beq_iff_eq.mp hf
  rw [h]
  congr 1
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa using hL

/-- `encode_eq_of_encoding` from an equation of the literal bytes with the file's. -/
theorem encode_eq_of_encoding_eq {m : Wasm.Module} {L : List UInt8} {file : ByteArray}
    (h : Wasm.Encoding.encode m = .ok ⟨L.toArray⟩) (hL : L = file.data.toList) :
    Wasm.Encoding.encode m = .ok file :=
  encode_eq_of_encoding h (by rw [hL]; exact beq_self_eq_true _)

/-! The file theorem in parts.  The kernel keeps every term of a declaration's reduction until the
declaration ends, so the comparison of a module's bytes with a file of 533,391 bytes in one
declaration peaked at 15.4 GiB when checked alone, and the module at 16.5 GiB.  `file_theorems` compares the file in parts instead: the part
before the code section's bodies, groups of consecutive bodies, and the data section, each in a
declaration of its own, and joins them with the lemmas below.  A part's declaration states the
file's suffix from the part's offset on as the subterm of the file's literal list, so the kernel
compares only the part's bytes and finds the rest of the suffix the same term. -/

/-- The bytes of `assemble s bodies d` before the bodies, for a code payload of `payload` bytes
and `count` bodies. -/
def assembleHead (s : List (List UInt8)) (payload count : Nat) : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0] ++ s.getD 0 [] ++ s.getD 1 [] ++ s.getD 2 [] ++ s.getD 6 [] ++
    s.getD 3 [] ++ s.getD 4 [] ++ s.getD 5 [] ++
    (10 :: (Wasm.Encoding.unsigned 32 payload ++ Wasm.Encoding.unsigned 32 count))

theorem assemble_eq_head (s bodies : List (List UInt8)) (d : List UInt8) :
    Wasm.Encoding.assemble s bodies d =
      assembleHead s (Wasm.Encoding.codePayload bodies).length bodies.length ++
        (bodies.flatten ++ d) := by
  simp only [Wasm.Encoding.assemble, assembleHead, Wasm.Encoding.codePayload, List.append_assoc,
    List.cons_append]

/-- The length of the code payload, with the length `u` of its count's bytes given, so that a proof
that joins it to numerals compares the same terms. -/
theorem codePayload_length (bodies : List (List UInt8)) (u : Nat)
    (hu : (Wasm.Encoding.unsigned 32 bodies.length).length = u) :
    (Wasm.Encoding.codePayload bodies).length = u + ((bodies.drop 0).map List.length).sum := by
  simp [Wasm.Encoding.codePayload, ← hu]

/-- The bytes of the bodies from `i` on, followed by `d`, as those of the `j` bodies from `i` and
then those from `k = i + j` on.  The index `k` is a parameter, so that a proof that joins these
equations for consecutive groups compares the same terms. -/
theorem flatten_drop_append (L : List (List UInt8)) (i j k : Nat) (hk : i + j = k)
    (d : List UInt8) :
    (L.drop i).flatten ++ d = ((L.drop i).take j).flatten ++ ((L.drop k).flatten ++ d) := by
  rw [← hk, ← List.append_assoc, ← List.flatten_append, ← List.drop_drop, List.take_append_drop]

/-- The lengths of the bodies from `i` on, as those of the `j` bodies from `i` and then those from
`k = i + j` on, with `k` a parameter as in `flatten_drop_append`. -/
theorem sum_drop_split (L : List (List UInt8)) (i j k : Nat) (hk : i + j = k) :
    ((L.drop i).map List.length).sum =
      (((L.drop i).take j).map List.length).sum + ((L.drop k).map List.length).sum := by
  rw [← hk, ← List.sum_append, ← List.map_append, ← List.drop_drop, List.take_append_drop]

theorem codesOk_of_length {bodies : List (List UInt8)} {N : Nat}
    (hN : (Wasm.Encoding.codePayload bodies).length = N)
    (h : (decide (bodies.length < 2 ^ 32) && decide (N < 2 ^ 32)) = true) :
    Wasm.Encoding.codesOk bodies = true := by
  rw [Wasm.Encoding.codesOk, hN]
  exact h

theorem add_eq_add {a b c d : Nat} (h₁ : a = c) (h₂ : b = d) : a + b = c + d := h₁ ▸ h₂ ▸ rfl

/-- `assemble s bodies d` is the literal list `lit` that holds the bytes before the bodies and
then `rest`, the bodies' bytes followed by `d`. -/
theorem assemble_of_parts {s bodies : List (List UInt8)} {d lit rest : List UInt8} {N nb : Nat}
    (hN : (Wasm.Encoding.codePayload bodies).length = N) (hnb : bodies.length = nb)
    (hrest : (bodies.drop 0).flatten ++ d = rest) (hhead : lit = assembleHead s N nb ++ rest) :
    Wasm.Encoding.assemble s bodies d = lit := by
  rw [hhead, ← hrest, List.drop_zero, assemble_eq_head, hN, hnb]

/-- The file that holds `encode m` decodes to `m` when the bytes of `encode m` decode to `m`. -/
theorem decode_eq_of_file {m : Wasm.Module} {file bytes : ByteArray}
    (hfile : Wasm.Encoding.encode m = .ok file) (henc : Wasm.Encoding.encode m = .ok bytes)
    (hdec : Wasm.Encoding.decode bytes = .ok m) : Wasm.Encoding.decode file = .ok m := by
  rw [Except.ok.inj (hfile.symm.trans henc)]
  exact hdec

open Meta in
/-- The number of first conjuncts that lead from a byte theorem's statement to an existential
`∃ bytes, encode m = .ok bytes ∧ decode bytes = .ok m ∧ …`, and whether the existential has a
conjunct after the decoding. -/
private meta partial def bytesShape (type : Expr) : MetaM (Nat × Bool) := do
  let type ← whnf type
  if let some (first, _) := type.and? then
    let (depth, rest) ← bytesShape first
    return (depth + 1, rest)
  let unexpected := m!"file_theorems: a byte theorem states \
    `∃ bytes, encode m = .ok bytes ∧ decode bytes = .ok m ∧ …` or a conjunction whose first part \
    leads to one, not{indentExpr type}"
  let .app (.app (.const ``Exists _) α) predicate := type | throwError unexpected
  withLocalDeclD `bytes α fun bytes => do
    let some (_, decoded) := (← whnf (predicate.beta #[bytes])).and? | throwError unexpected
    return (0, (← whnf decoded).isAppOf ``And)

/-- The elements of the literal list `e`. -/
meta def listElems (e : Expr) : Array Expr := Id.run do
  let mut e := e
  let mut out := #[]
  while e.isAppOfArity ``List.cons 3 do
    out := out.push e.appFn!.appArg!
    e := e.appArg!
  return out

/-- The suffix of the literal list `e` after `n` elements, a subterm of `e`. -/
meta def listDrop (e : Expr) (n : Nat) : Expr := Id.run do
  let mut e := e
  for _ in [0:n] do
    e := e.appArg!
  return e

/-- The number of bytes of `Wasm.Encoding.unsigned 32 v` for `v < 2 ^ 35`, which `codesOk` and the
32-bit counts of a module bound. -/
meta def unsignedLength (v : Nat) : Nat :=
  if v < 128 then 1 else 1 + unsignedLength (v / 128)
decreasing_by omega

open Meta in
/-- Adds the theorem `name : type` with the proof `Eq.refl` of its right side, which the kernel
checks by reduction. -/
meta def addRefl (name : Name) (type : Expr) : MetaM Expr := do
  let some (_, _, rhs) := type.eq? | throwError "addRefl: {type} is not an equation"
  let proof ← mkExpectedTypeHint (← mkEqRefl rhs) type
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  return mkConst name

/-- The groups of consecutive bodies of the lengths `lens`, each of at least `chunk` bytes but the
last: the first body, the number of bodies, and the bytes of each. -/
public meta def bodyGroups (lens : Array Nat) (chunk : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut groups := #[]
  let mut i := 0
  while i < lens.size do
    let mut j := 0
    let mut bytes := 0
    while i + j < lens.size && (j == 0 || bytes < chunk) do
      bytes := bytes + lens[i + j]!
      j := j + 1
    groups := groups.push (i, j, bytes)
    i := i + j
  return groups

open Meta in
/-- `(((B.drop i).take j).map List.length).sum` for the bodies `B`. -/
meta def groupSum (B : Expr) (i j : Nat) : MetaM Expr := do
  let lengthFn := mkApp (Lean.mkConst ``List.length [.zero]) (Lean.mkConst ``UInt8)
  mkAppM ``List.sum #[← mkAppM ``List.map #[lengthFn,
    ← mkAppM ``List.take #[mkNatLit j, ← mkAppM ``List.drop #[mkNatLit i, B]]]]

open Meta in
/-- Adds `name_g : (((B.drop i).take j).map List.length).sum = bytes` for each group of
`groups`, each a declaration of its own, and returns the proof of `(codePayload B).length = N`
for the bodies `B` of the lengths `lens`, joined by `sum_drop_split`.  The kernel walks each
body's bytes in its group's declaration only, where an evaluation of `codePayload B` walks all of
them in one. -/
public meta def payloadLength (name : Name) (B : Expr) (lens : Array Nat)
    (groups : Array (Nat × Nat × Nat)) : MetaM Expr := do
  let mut sums := #[]
  for g in [0:groups.size] do
    let (first, count, bytes) := groups[g]!
    sums := sums.push (← withCurrHeartbeats <| do
      addRefl (name.appendAfter s!"_{g}") (← mkEq (← groupSum B first count) (mkNatLit bytes)))
  withCurrHeartbeats do
    let lengthFn := mkApp (Lean.mkConst ``List.length [.zero]) (Lean.mkConst ``UInt8)
    let sumDrop (i : Nat) : MetaM Expr := do
      mkAppM ``List.sum #[← mkAppM ``List.map #[lengthFn, ← mkAppM ``List.drop #[mkNatLit i, B]]]
    let nb := lens.size
    let mut acc ← mkExpectedTypeHint (← mkEqRefl (mkNatLit 0)) (← mkEq (← sumDrop nb) (mkNatLit 0))
    let mut rest := 0
    for g' in [0:groups.size] do
      let g := groups.size - 1 - g'
      let (first, count, bytes) := groups[g]!
      rest := rest + bytes
      let next := first + count
      let hk ← mkEqRefl (mkNatLit next)
      let split ← mkAppM ``sum_drop_split #[B, mkNatLit first, mkNatLit count, mkNatLit next,
        ← mkExpectedTypeHint hk (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit first, mkNatLit count])
          (mkNatLit next))]
      acc ← mkExpectedTypeHint (← mkEqTrans split (← mkAppM ``add_eq_add #[sums[g]!, acc]))
        (← mkEq (← sumDrop first) (mkNatLit rest))
    let total := lens.foldl (· + ·) 0
    let add := mkApp (mkApp4 (Lean.mkConst ``HAdd.hAdd [.zero, .zero, .zero]) (Lean.mkConst ``Nat)
      (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
        (← synthInstance (← mkAppM ``HAdd #[Lean.mkConst ``Nat, Lean.mkConst ``Nat,
          Lean.mkConst ``Nat]))) (mkNatLit (unsignedLength lens.size))
    let u := unsignedLength nb
    let countBytes ← mkAppM ``List.length
      #[← mkAppM ``Wasm.Encoding.unsigned #[mkNatLit 32, ← mkAppM ``List.length #[B]]]
    let hu ← mkExpectedTypeHint (← mkEqRefl (mkNatLit u)) (← mkEq countBytes (mkNatLit u))
    mkExpectedTypeHint
      (← mkEqTrans (← mkAppM ``codePayload_length #[B, mkNatLit u, hu]) (← mkCongrArg add acc))
      (← mkEq (← mkAppM ``List.length #[← mkAppM ``Wasm.Encoding.codePayload #[B]])
        (mkNatLit (u + total)))

open Meta in
/-- The proof of `claim`, `encode p.module = .ok file` for the file's literal in `claim`, from the
literal bytes `p.sections`, `p.bodies`, and `p.data` that `verified_compile` states and
`p.encoded`, in parts: `name_head` for the bytes before the bodies, `name_part_g` for the `g`-th
group of consecutive bodies of at least `chunk` bytes, and `name_tail` for the data section, each
a declaration of its own, with the length of the bodies from `p.payload_length` when it exists
and from `name_sum_g` otherwise. -/
private meta def fileInParts (name : Name) (sections bodies data encoded encoding : Name)
    (payloadLength? : Option Name) (claim : Expr) (chunk : Nat) : MetaM Expr := do
  let some (_, _, okFile) := claim.eq? | throwError "file_theorems: the statement {claim}"
  let fileE := okFile.appArg!
  let lit := fileE.appArg!.appArg!
  let n := (listElems lit).size
  let bodyLens := (listElems (← getConstInfoDefn bodies).value).map fun b => (listElems b).size
  let dataLen := (listElems (← getConstInfoDefn data).value).size
  let nb := bodyLens.size
  let total := bodyLens.foldl (· + ·) 0
  unless total + dataLen ≤ n do
    throwError "file_theorems: the file has {n} bytes, fewer than the module's bodies and data"
  let headLen := n - total - dataLen
  let payload := unsignedLength nb + total
  let groups := bodyGroups bodyLens chunk
  let B := Lean.mkConst bodies
  let S := Lean.mkConst sections
  let D := Lean.mkConst data
  let listTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``UInt8)
  let group (i j : Nat) : MetaM Expr := do
    mkAppM ``List.flatten #[← mkAppM ``List.take #[mkNatLit j, ← mkAppM ``List.drop #[mkNatLit i, B]]]
  -- The parts' declarations, at the offsets of the groups in the file.
  let head ← withCurrHeartbeats <| do
    addRefl (name.appendAfter "_head") (← mkEq lit (← mkAppM ``HAppend.hAppend
      #[← mkAppM ``assembleHead #[S, mkNatLit payload, mkNatLit nb], listDrop lit headLen]))
  let mut parts := #[]
  let mut offset := headLen
  for g in [0:groups.size] do
    let (first, count, bytes) := groups[g]!
    parts := parts.push (offset, ← withCurrHeartbeats <| do
      addRefl (name.appendAfter s!"_part_{g}") (← mkEq (listDrop lit offset)
        (← mkAppM ``HAppend.hAppend #[← group first count, listDrop lit (offset + bytes)])))
    offset := offset + bytes
  let tail ← withCurrHeartbeats <| do
    addRefl (name.appendAfter "_tail") (← mkEq (listDrop lit (n - dataLen)) D)
  let hN ← match payloadLength? with
    | some thm => pure (Lean.mkConst thm)
    | none => payloadLength (name.appendAfter "_sum") B bodyLens groups
  withCurrHeartbeats do
    -- `acc : (bodies.drop i).flatten ++ data = the file's suffix from the body i on`.
    let flatDrop (i : Nat) : MetaM Expr := do
      mkAppM ``HAppend.hAppend #[← mkAppM ``List.flatten #[← mkAppM ``List.drop #[mkNatLit i, B]], D]
    let mut acc ← mkExpectedTypeHint (← mkEqSymm tail)
      (← mkEq (← flatDrop nb) (listDrop lit (n - dataLen)))
    for g' in [0:groups.size] do
      let g := groups.size - 1 - g'
      let (first, count, _) := groups[g]!
      let (o, part) := parts[g]!
      let append ← withLocalDeclD `x listTy fun x => do
        mkLambdaFVars #[x] (← mkAppM ``HAppend.hAppend #[← group first count, x])
      let next := first + count
      let hk ← mkExpectedTypeHint (← mkEqRefl (mkNatLit next))
        (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit first, mkNatLit count]) (mkNatLit next))
      let unfold ← mkAppM ``flatten_drop_append #[B, mkNatLit first, mkNatLit count, mkNatLit next,
        hk, D]
      acc ← mkExpectedTypeHint
        (← mkEqTrans unfold (← mkEqTrans (← mkCongrArg append acc) (← mkEqSymm part)))
        (← mkEq (← flatDrop first) (listDrop lit o))
    let hnb ← mkExpectedTypeHint (← mkEqRefl (mkNatLit nb))
      (← mkEq (← mkAppM ``List.length #[B]) (mkNatLit nb))
    let assembled ← mkAppM ``assemble_of_parts #[hN, hnb, acc, head]
    let encodedE := Lean.mkConst encoded
    let fileList ← mkAppM ``Array.toList #[← mkAppM ``ByteArray.data #[fileE]]
    let hL ← mkExpectedTypeHint assembled (← mkEq (Lean.mkConst encoding) fileList)
    mkAppOptM ``encode_eq_of_encoding_eq
      #[none, none, some fileE, some (← mkAppM ``And.left #[encodedE]), some hL]

/-- `file_theorems name p "path" from b₁, …, bₙ` states the theorems of a file module, for the
module `p.module` and the file at `path`, relative to the directory of the source file, and prints
the axioms of each:

```
theorem name_file : Wasm.Encoding.encode p.module = .ok (binary_file% "path")
theorem name_file_decode : Wasm.Encoding.decode (binary_file% "path") = .ok p.module
```

When `verified_compile` states the literal bytes of `p.encoded`, the kernel compares them with the
file in parts (`fileInParts`): the bytes before the bodies in `name_file_head`, each group of
consecutive bodies of at least 131,072 bytes but the last in `name_file_part_g`, and the data section in
`name_file_tail`, each in a declaration of its own, with the bodies' length from
`p.payload_length`.  Each part's declaration also states the file's suffix after the part, whose
check costs time in proportion to the suffix, so larger parts take less time and more memory: the
Scheme module's file of 535,800 bytes took 287 s at a peak of 3.8 GiB in parts of 32,768 bytes and
173 s at 4.6 GiB in parts of 131,072 bytes, where one declaration had taken 91 s at 16.5 GiB for
the 533,391 bytes of an earlier version.
Otherwise it compares the file with the bytes of `encode p.module`, which it evaluates.  The second proof takes
the bytes of `encode p.module` and their decoding from the byte theorem `b₁`, whose statement is
`∃ bytes, encode p.module = .ok bytes ∧ decode bytes = .ok p.module ∧ …` or a conjunction whose
first part leads to such a statement.  That proof contains every `bᵢ`, so its axiom report covers
them all.  Without `from`, the second theorem follows from `Wasm.Encoding.decode_encode`, and the
kernel checks the decoder's limit on the locals of each function. -/
syntax (name := fileTheorems) "file_theorems " ident ident str (" from " term,+)? : command

open Meta Command in
@[command_elab fileTheorems] meta def elabFileTheorems : CommandElab := fun stx => do
  let `(file_theorems $name $p $path $[from $bytes,*]?) := stx | throwUnsupportedSyntax
  let fileId := mkIdent (name.getId.appendAfter "_file")
  let decodeId := mkIdent (name.getId.appendAfter "_file_decode")
  let moduleId := mkIdent (p.getId ++ `module)
  let encodedId := mkIdent (p.getId ++ `encoded)
  let byParts := (← resolveGlobalName encodedId.getId).any (·.2.isEmpty)
  let fileProof ← `(encode_eq_of_toList (by decide +kernel))
  let decodeProof ← match bytes with
    | none => `(Wasm.Encoding.decode_encode $moduleId _ (by decide +kernel) $fileId)
    | some bytes =>
      let bytes := bytes.getElems
      let all ← bytes.pop.foldrM (fun b acc => `(And.intro $b $acc)) bytes.back!
      let (depth, rest) ← liftTermElabM do
        bytesShape (← instantiateMVars (← inferType (← elabTermAndSynthesize all none)))
      let mut source := all
      for _ in [0:depth] do
        source ← `(And.left $source)
      if rest then
        `(by obtain ⟨_, henc, hdec, _⟩ := $source; exact decode_eq_of_file $fileId henc hdec)
      else
        `(by obtain ⟨_, henc, hdec⟩ := $source; exact decode_eq_of_file $fileId henc hdec)
  if byParts then
    -- The comparison in parts of the literal bytes that `verified_compile` states with the file.
    let constant (suffix : Name) : CommandElabM Name :=
      liftCoreM <| realizeGlobalConstNoOverload (mkIdent (p.getId ++ suffix))
    let names ← [`sections, `bodies, `data, `encoded, `encoding].mapM constant
    let payload? ← if (← resolveGlobalName (p.getId ++ `payload_length)).any (·.2.isEmpty) then
        pure (some (← constant `payload_length))
      else pure none
    let fileName := (← getCurrNamespace) ++ fileId.getId
    let claimStx ← `(Wasm.Encoding.encode $moduleId = .ok (binary_file% $path))
    withScope (fun scope => { scope with opts := maxRecDepth.set scope.opts 100000 }) <|
      liftTermElabM do
        let claim ← instantiateMVars (← Term.elabType claimStx)
        Term.synthesizeSyntheticMVarsNoPostponing
        let claim ← instantiateMVars claim
        let proof ← fileInParts fileName names[0]! names[1]! names[2]! names[3]! names[4]!
          payload? claim 131072
        addDecl (.thmDecl { name := fileName, levelParams := [], type := claim, value := proof })
  else
    elabCommand (← `(set_option maxRecDepth 100000 in
      theorem $fileId : Wasm.Encoding.encode $moduleId = .ok (binary_file% $path) := $fileProof))
  elabCommand (← `(set_option maxRecDepth 100000 in
    theorem $decodeId : Wasm.Encoding.decode (binary_file% $path) = .ok $moduleId :=
      $decodeProof))
  elabCommand (← `(#print axioms $fileId))
  elabCommand (← `(#print axioms $decodeId))

end LeanExe.Pipeline
