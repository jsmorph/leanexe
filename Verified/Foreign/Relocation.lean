module

public import Verified.Wasi.PureTransportExecution
public import LeanExe.Pipeline.Aborts

@[expose] public section

/-!
Relocation of a module without imports into a module that imports `shift` functions first, and
the exact transport of its execution.  Every defined function keeps its position among the
defined functions, so its index and every `call` grow by `shift`, and the function types keep
their positions.  For every fuel, a run of a relocated function equals the run of the original,
whatever the two host environments, since the relocated code calls no import.  The WASI modules
use the same relocation with the shift `3 + calls.length` and a shift of the types
(`Verified.Wasi.Relocation`).  This module states it for any shift with the WASI module's
per-instruction lemmas, and the WASI forms become its instances once that module takes the shift
as a parameter.
-/

namespace Verified.Foreign.Relocation

open Wasm Verified.Wasi Verified.Wasi.PureTransport

mutual
  def instruction (shift : Nat) : Instruction → Instruction
    | .call index => .call (shift + index)
    | .block ps rs body pts rts => .block ps rs (program shift body) pts rts
    | .loop ps rs body pts rts => .loop ps rs (program shift body) pts rts
    | .iff ps rs yes no pts rts => .iff ps rs (program shift yes) (program shift no) pts rts
    | other => other

  def program (shift : Nat) : Program → Program
    | [] => []
    | head :: tail => instruction shift head :: program shift tail
end

def function (shift : Nat) (source : Function) : Function :=
  { source with body := program shift source.body }

/-- The relation of a module without imports to one that imports `shift` functions and holds the
relocated functions at the same positions. -/
structure Layout (shift : Nat) (source target : Module) : Prop where
  sourceImports : source.imports = []
  targetImports : target.imports.length = shift
  functions : ∀ {index : Nat} {f : Function}, source.funcs[index]? = some f →
    target.funcs[index]? = some (function shift f)
  memory64 : target.memIs64 = source.memIs64
  memoryCap : target.memoryCap = source.memoryCap

theorem relocate_atomic {shift : Nat} {inst : Instruction} (hForm : Encoding.InstructionForm inst)
    (hAtomic : atomic inst = true) : instruction shift inst = inst := by
  cases hForm <;> simp_all only [atomic, instruction, Bool.false_eq_true]

@[simp] theorem restore_unit (store : Store Unit) : restore () store = store := by
  change { store with host := () } = store
  rw [Subsingleton.elim () store.host]

@[simp] theorem liftContinuation_unit (c : Continuation Unit) : liftContinuation () c = c := by
  cases c <;> simp only [liftContinuation, restore_unit]

@[simp] theorem liftResult_unit (r : Result Unit) : liftResult () r = r := by
  cases r <;> simp only [liftResult, restore_unit]

def InstructionAt (shift : Nat) (source target : Module) (fuel : Nat) (inst : Instruction) :
    Prop :=
  ∀ (initial : Store Unit) (locals : Locals) (sourceHost targetHost : HostEnv Unit),
    execOne fuel target initial locals (instruction shift inst) targetHost =
        execOne fuel source initial locals inst sourceHost ∧
      NoReturnCall (execOne fuel source initial locals inst sourceHost)

def ProgramAt (shift : Nat) (source target : Module) (fuel : Nat) (code : Program) : Prop :=
  ∀ (initial : Store Unit) (locals : Locals) (sourceHost targetHost : HostEnv Unit),
    exec fuel target initial locals (program shift code) targetHost =
        exec fuel source initial locals code sourceHost ∧
      NoReturnCall (exec fuel source initial locals code sourceHost)

def EntryAt (shift : Nat) (source target : Module) (fuel index : Nat) : Prop :=
  ∀ (initial : Store Unit) (args : List Value) (sourceHost targetHost : HostEnv Unit),
    run fuel target (shift + index) initial args targetHost =
      run fuel source index initial args sourceHost

theorem program_at_of_instruction {shift : Nat} {source target : Module} {fuel : Nat}
    (hOne : ∀ inst, Encoding.InstructionForm inst →
      Wasi.Relocation.instructionClosed source.funcs.length inst = true →
      InstructionAt shift source target fuel inst) :
    ∀ code, Encoding.ProgramForm code →
      Wasi.Relocation.programClosed source.funcs.length code = true →
      ProgramAt shift source target fuel code := by
  intro code
  induction code with
  | nil =>
      intro _ _ initial locals sourceHost targetHost
      simp only [program, exec, NoReturnCall, and_self]
  | cons head tail ih =>
      intro hForm hClosed initial locals sourceHost targetHost
      cases hForm with
      | cons _ _ hHead hTail =>
        simp only [Wasi.Relocation.programClosed, Bool.and_eq_true] at hClosed
        obtain ⟨hHeadEq, hHeadNoTail⟩ :=
          hOne head hHead hClosed.1 initial locals sourceHost targetHost
        simp only [program, exec]
        rw [hHeadEq]
        cases hExec : execOne fuel source initial locals head sourceHost with
        | Fallthrough store locals' => exact ih hTail hClosed.2 store locals' sourceHost targetHost
        | Break label store locals' => exact ⟨rfl, trivial⟩
        | Return store values => exact ⟨rfl, trivial⟩
        | Trap store message => exact ⟨rfl, trivial⟩
        | Invalid message => exact ⟨rfl, trivial⟩
        | OutOfFuel => exact ⟨rfl, trivial⟩
        | ReturnCall entry store values => simp only [hExec, NoReturnCall] at hHeadNoTail
        | Throwing tag values store locals' => exact ⟨rfl, trivial⟩

theorem entry_at_of_program {shift : Nat} {source target : Module} {fuel : Nat}
    (layout : Layout shift source target) (profile : Wasi.Relocation.Profile source)
    (hCode : ∀ code, Encoding.ProgramForm code →
      Wasi.Relocation.programClosed source.funcs.length code = true →
      ProgramAt shift source target fuel code) :
    ∀ index, index < source.funcs.length → EntryAt shift source target fuel index := by
  intro index hIndex initial args sourceHost targetHost
  have hFunction : source.funcs[index]? = some source.funcs[index] :=
    List.getElem?_eq_getElem hIndex
  obtain ⟨hForm, hClosed⟩ := profile _ (List.mem_of_getElem? hFunction)
  have h := run_frame_at_with (World := Unit) layout.sourceImports layout.targetImports hFunction
    (layout.functions hFunction) ⟨rfl, rfl, rfl⟩ fuel initial () args sourceHost targetHost
    (fun locals => by
      simpa only [function, restore_unit, liftContinuation_unit] using
        (hCode _ hForm hClosed initial locals sourceHost targetHost).1)
    (fun locals => (hCode _ hForm hClosed initial locals sourceHost targetHost).2)
  simpa only [restore_unit, liftResult_unit] using h

theorem block_at {shift : Nat} {source target : Module} {fuel : Nat}
    (types : List ValueType) (body : Program)
    (hBody : ProgramAt shift source target fuel body) :
    InstructionAt shift source target (fuel + 1) (.block 0 types.length body [] types) := by
  intro initial locals sourceHost targetHost
  obtain ⟨hBodyEq, hBodyNoTail⟩ := hBody initial locals sourceHost targetHost
  simp only [instruction, execOne.eq_def]
  rw [hBodyEq]
  cases hExec : exec fuel source initial locals body sourceHost with
  | Fallthrough store locals' => exact ⟨rfl, trivial⟩
  | Break label store locals' => cases label <;> exact ⟨rfl, trivial⟩
  | Return store values => exact ⟨rfl, trivial⟩
  | Trap store message => exact ⟨rfl, trivial⟩
  | Invalid message => exact ⟨rfl, trivial⟩
  | OutOfFuel => exact ⟨rfl, trivial⟩
  | ReturnCall entry store values => simp only [hExec, NoReturnCall] at hBodyNoTail
  | Throwing tag values store locals' => exact ⟨rfl, trivial⟩

theorem loop_at {shift : Nat} {source target : Module} {fuel : Nat}
    (types : List ValueType) (body : Program)
    (hBody : ProgramAt shift source target fuel body)
    (hRepeat : InstructionAt shift source target fuel (.loop 0 types.length body [] types)) :
    InstructionAt shift source target (fuel + 1) (.loop 0 types.length body [] types) := by
  intro initial locals sourceHost targetHost
  obtain ⟨hBodyEq, hBodyNoTail⟩ := hBody initial locals sourceHost targetHost
  simp only [instruction, execOne_loop_succ]
  rw [hBodyEq]
  cases hExec : exec fuel source initial locals body sourceHost with
  | Fallthrough store locals' => exact ⟨rfl, trivial⟩
  | Break label store locals' =>
      cases label with
      | zero =>
          simpa only [instruction] using
            hRepeat store { locals' with values := locals'.values.take 0 ++ locals.values.drop 0 }
              sourceHost targetHost
      | succ label => exact ⟨rfl, trivial⟩
  | Return store values => exact ⟨rfl, trivial⟩
  | Trap store message => exact ⟨rfl, trivial⟩
  | Invalid message => exact ⟨rfl, trivial⟩
  | OutOfFuel => exact ⟨rfl, trivial⟩
  | ReturnCall entry store values => simp only [hExec, NoReturnCall] at hBodyNoTail
  | Throwing tag values store locals' => exact ⟨rfl, trivial⟩

theorem iff_at {shift : Nat} {source target : Module} {fuel : Nat}
    (types : List ValueType) (yes no : Program)
    (hYes : InstructionAt shift source target (fuel + 1) (.block 0 types.length yes [] types))
    (hNo : InstructionAt shift source target (fuel + 1) (.block 0 types.length no [] types)) :
    InstructionAt shift source target (fuel + 1) (.iff 0 types.length yes no [] types) := by
  intro initial locals sourceHost targetHost
  simp only [instruction]
  cases hValues : locals.values with
  | nil => simp only [execOne.eq_def, hValues, NoReturnCall, and_self]
  | cons value values =>
      cases value with
      | i32 condition =>
          simp only [iff_to_block (host := targetHost) hValues,
            iff_to_block (host := sourceHost) hValues]
          by_cases hCondition : condition ≠ 0
          · simpa only [ite_eq_left hCondition, instruction] using
              hYes initial { locals with values := values } sourceHost targetHost
          · simpa only [ite_eq_right hCondition, instruction] using
              hNo initial { locals with values := values } sourceHost targetHost
      | _ => simp only [execOne.eq_def, hValues, NoReturnCall, and_self]

theorem call_at {shift : Nat} {source target : Module} {fuel index : Nat}
    (hRun : EntryAt shift source target fuel index) :
    InstructionAt shift source target (fuel + 1) (.call index) := by
  intro initial locals sourceHost targetHost
  simp only [instruction, execOne.eq_def]
  rw [hRun initial locals.values sourceHost targetHost]
  cases run fuel source index initial locals.values sourceHost <;> exact ⟨rfl, trivial⟩

theorem transport_fuel {shift : Nat} {source target : Module}
    (layout : Layout shift source target) (profile : Wasi.Relocation.Profile source) :
    ∀ fuel,
      (∀ inst, Encoding.InstructionForm inst →
        Wasi.Relocation.instructionClosed source.funcs.length inst = true →
        InstructionAt shift source target fuel inst) ∧
      (∀ code, Encoding.ProgramForm code →
        Wasi.Relocation.programClosed source.funcs.length code = true →
        ProgramAt shift source target fuel code) ∧
      (∀ index, index < source.funcs.length → EntryAt shift source target fuel index) := by
  intro fuel
  induction fuel with
  | zero =>
      have hOne : ∀ inst, Encoding.InstructionForm inst →
          Wasi.Relocation.instructionClosed source.funcs.length inst = true →
          InstructionAt shift source target 0 inst := by
        intro inst _ _ initial locals sourceHost targetHost
        simp only [execOne.eq_def, NoReturnCall, and_self]
      have hCode := program_at_of_instruction hOne
      exact ⟨hOne, hCode, entry_at_of_program layout profile hCode⟩
  | succ fuel ih =>
      obtain ⟨ihOne, ihCode, ihRun⟩ := ih
      have hOne : ∀ inst, Encoding.InstructionForm inst →
          Wasi.Relocation.instructionClosed source.funcs.length inst = true →
          InstructionAt shift source target (fuel + 1) inst := by
        intro inst hForm hClosed
        by_cases hAtomic : atomic inst = true
        · intro initial locals sourceHost targetHost
          rw [relocate_atomic hForm hAtomic]
          simpa only [restore_unit, liftContinuation_unit] using
            atomic_transport (World := Unit) layout.memory64 layout.memoryCap hForm hAtomic
              (fuel + 1) initial () locals sourceHost targetHost
        · cases hForm with
          | call index bound =>
              have hIndex : index < source.funcs.length := of_decide_eq_true
                (by simpa only [Wasi.Relocation.instructionClosed] using hClosed)
              exact call_at (ihRun index hIndex)
          | block types body hTypes hBody =>
              exact block_at types body (ihCode body hBody hClosed)
          | loop types body hTypes hBody =>
              exact loop_at types body (ihCode body hBody hClosed)
                (ihOne _ (.loop types body hTypes hBody) hClosed)
          | iff types yes no hTypes hYes hNo =>
              simp only [Wasi.Relocation.instructionClosed, Bool.and_eq_true] at hClosed
              exact iff_at types yes no
                (block_at types yes (ihCode yes hYes hClosed.1))
                (block_at types no (ihCode no hNo hClosed.2))
          | _ => simp [atomic] at hAtomic
      have hCode := program_at_of_instruction hOne
      exact ⟨hOne, hCode, entry_at_of_program layout profile hCode⟩

/-- A run of a relocated function equals the run of the original at every fuel, whatever the
two host environments. -/
theorem run_transport {shift : Nat} {source target : Module}
    (layout : Layout shift source target) (profile : Wasi.Relocation.Profile source)
    {index : Nat} (hIndex : index < source.funcs.length) (fuel : Nat) (initial : Store Unit)
    (args : List Value) (sourceHost targetHost : HostEnv Unit) :
    run fuel target (shift + index) initial args targetHost =
      run fuel source index initial args sourceHost :=
  (transport_fuel layout profile fuel).2.2 index hIndex initial args sourceHost targetHost

theorem runs_transport {shift : Nat} {source target : Module}
    (layout : Layout shift source target) (profile : Wasi.Relocation.Profile source)
    {index : Nat} (hIndex : index < source.funcs.length) {aborts : Bool}
    {sourceHost targetHost : HostEnv Unit} {initial : Store Unit} {args : List Value}
    {P : Store Unit → List Value → Prop}
    (h : Runs aborts sourceHost source index initial args P) :
    Runs aborts targetHost target (shift + index) initial args P := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun fuel hFuel => ?_⟩
  rw [run_transport layout profile hIndex fuel initial args sourceHost targetHost]
  exact hN fuel hFuel

end Verified.Foreign.Relocation
