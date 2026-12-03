module

public import LeanExe.Encoding.Completeness.Writes

@[expose] public section

/-! An encoder of function bodies that writes into the bytes after them, for the checks that
`verified_compile` makes in the kernel.  `program` appends the bytes of a block's body to the bytes
that follow it in the block, so the kernel's evaluation of `functionBody` copies each byte once for
each block that encloses it: the check of a Scheme function nested 35 blocks deep made 778,000
steps of `List.append` for 22,000 bytes.  `programInto` writes each byte once.  `funcOk_eq_into`
states that `funcOk`, the claim of `p.func_ok_k`, equals `funcOkInto`, which the kernel evaluates
in its place. -/

namespace Wasm.Encoding

mutual
  /-- The bytes of `instruction instr` before `acc`. -/
  def instructionInto (instr : Wasm.Instruction) (acc : List UInt8) : Option (List UInt8) :=
    match instr with
    | .block 0 count body [] types =>
        if count = types.length then
          match blockType types with
          | .ok typeBytes => (programInto body (0x0b :: acc)).map (0x02 :: typeBytes.val ++ ·)
          | .error _ => none
        else none
    | .loop 0 count body [] types =>
        if count = types.length then
          match blockType types with
          | .ok typeBytes => (programInto body (0x0b :: acc)).map (0x03 :: typeBytes.val ++ ·)
          | .error _ => none
        else none
    | .iff 0 count thenBody elseBody [] types =>
        if count = types.length then
          match blockType types with
          | .ok typeBytes =>
              ((programInto elseBody (0x0b :: acc)).bind fun elseBytes =>
                programInto thenBody (0x05 :: elseBytes)).map (0x04 :: typeBytes.val ++ ·)
          | .error _ => none
        else none
    | instr => (instruction instr).toOption.map (·.val ++ acc)
  termination_by structural instr

  /-- The bytes of `program code` before `acc`. -/
  def programInto (code : Wasm.Program) (acc : List UInt8) : Option (List UInt8) :=
    match code with
    | [] => some acc
    | head :: tail => (programInto tail acc).bind (instructionInto head)
  termination_by structural code
end

mutual
  theorem instructionInto_eq (instr : Wasm.Instruction) (acc : List UInt8) :
      instructionInto instr acc = (instruction instr).toOption.map (·.val ++ acc) := by
    unfold instructionInto
    split
    · rename_i count body types
      rw [instruction]
      by_cases h : count = types.length
      · simp only [h, ↓reduceIte, ↓reduceDIte]
        cases hb : blockType types with
        | error e => simp [Except.toOption, bind, Except.bind]
        | ok typeBytes =>
          simp only [programInto_eq body (0x0b :: acc)]
          cases hp : program body with
          | error e => simp [Except.toOption, bind, Except.bind]
          | ok bodyBytes => simp [Except.toOption, bind, Except.bind, pure, Except.pure]
      · simp [h, Except.toOption]
    · rename_i count body types
      rw [instruction]
      by_cases h : count = types.length
      · simp only [h, ↓reduceIte, ↓reduceDIte]
        cases hb : blockType types with
        | error e => simp [Except.toOption, bind, Except.bind]
        | ok typeBytes =>
          simp only [programInto_eq body (0x0b :: acc)]
          cases hp : program body with
          | error e => simp [Except.toOption, bind, Except.bind]
          | ok bodyBytes => simp [Except.toOption, bind, Except.bind, pure, Except.pure]
      · simp [h, Except.toOption]
    · rename_i count thenBody elseBody types
      rw [instruction]
      by_cases h : count = types.length
      · simp only [h, ↓reduceIte, ↓reduceDIte]
        cases hb : blockType types with
        | error e => simp [Except.toOption, bind, Except.bind]
        | ok typeBytes =>
          simp only [programInto_eq elseBody (0x0b :: acc)]
          cases he : program elseBody with
          | error e =>
            cases ht : program thenBody <;> simp [Except.toOption, bind, Except.bind]
          | ok elseBytes =>
            simp only [Except.toOption, Option.map_some, Option.bind_some,
              programInto_eq thenBody]
            cases ht : program thenBody with
            | error e => simp [bind, Except.bind]
            | ok thenBytes => simp [bind, Except.bind, pure, Except.pure]
      · simp [h, Except.toOption]
    · rfl
  termination_by sizeOf instr

  theorem programInto_eq (code : Wasm.Program) (acc : List UInt8) :
      programInto code acc = (program code).toOption.map (·.val ++ acc) := by
    unfold programInto
    split
    · rw [program]
      rfl
    · rename_i head tail
      rw [program, programInto_eq tail acc]
      cases hi : instruction head with
      | error e =>
        cases hp : program tail <;>
          simp [Except.toOption, bind, Except.bind, instructionInto_eq head, hi]
      | ok first =>
        cases hp : program tail with
        | error e => simp [Except.toOption, bind, Except.bind]
        | ok rest =>
          simp [Except.toOption, bind, Except.bind, pure, Except.pure, instructionInto_eq head,
            hi]
  termination_by sizeOf code
end

/-- `functionBody` through `programInto`. -/
def functionBodyInto (func : Wasm.Function) : Option (List UInt8) := do
  let locals ← (vector localEntry func.locals).toOption
  let payload ← (programInto func.body [0x0b]).map (locals.val ++ ·)
  if payload.length < 2 ^ 32 then some (unsigned 32 payload.length ++ payload) else none

theorem functionBodyInto_eq (func : Wasm.Function) :
    functionBodyInto func = (functionBody func).toOption.map (·.val) := by
  unfold functionBodyInto functionBody
  rw [programInto_eq]
  cases hl : vector localEntry func.locals with
  | error e => simp [Except.toOption, bind, Except.bind]
  | ok locals =>
    cases hp : program func.body with
    | error e => simp [Except.toOption, bind, Except.bind]
    | ok body =>
      simp only [Except.toOption, bind, Except.bind, Option.bind_some, Option.map_some]
      simp only [sized, u32, List.length_append, List.length_cons, List.length_nil]
      by_cases h : locals.val.length + body.val.length + 1 < 4294967296
      · have h' : locals.val.length + (body.val.length + 1) < 4294967296 := by omega
        simp [h', bind, Except.bind, pure, Except.pure, List.append_assoc, Nat.add_assoc]
      · have h' : ¬locals.val.length + (body.val.length + 1) < 4294967296 := by omega
        simp [h, h', bind, Except.bind]

/-- `funcOk` through `functionBodyInto`. -/
def funcOkInto (f : Wasm.Function) (b : List UInt8) : Bool :=
  functionBodyInto f == some b && decide (f.locals.length ≤ Decoder.maxLocals)

theorem funcOk_eq_into (f : Wasm.Function) (b : List UInt8) : funcOk f b = funcOkInto f b := by
  rw [funcOk, funcOkInto, functionBodyInto_eq]

/-- `funcOk` of the function at index `k` of `funcs` from `funcOkInto` of the function `f` at that
index, so that the kernel evaluates the encoding of `f`, which `verified_compile` states as a
literal, and does not compute the function again. -/
theorem funcOk_of_getElem? {funcs : List Wasm.Function} {k : Nat} {f : Wasm.Function}
    {b : List UInt8} (h : funcs[k]? = some f) (hf : funcOkInto f b = true) :
    funcOk funcs[k]! b = true := by
  rw [List.getElem!_eq_getElem?_getD, h, Option.getD_some, funcOk_eq_into]
  exact hf

end Wasm.Encoding
