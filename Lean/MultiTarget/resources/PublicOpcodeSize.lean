import PublicSequence

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 235000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace OpcodeSize
open UniformCircuit.Routine.Streaming
open Layers (Row)
variable {p : Profile}

/-! Static control size of the finite opcode dispatch. Every literal
ciphertext is an admissible instruction parameter. The construction of
a dependent bind allocates the start state of each branch even when a
particular source family never emits that instruction. -/
theorem cipher_card (p : Profile) : Fintype.card (Source.Cipher p) = 2 ^ Source.latchWidth p := by
  let e : Source.Cipher p ≃ (Source.Position p → Bool) :=
    ⟨Source.fill,Source.ciphertext,Source.ciphertext_roundtrip,Source.Adaptive.Readout.Packed.unpack⟩
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_bool,Source.latch_exact]

theorem opcode_card (p : Profile) : 2 ^ Source.latchWidth p ≤ Fintype.card (Source.Opcode p) := by
  rw [← cipher_card]
  exact Fintype.card_le_of_injective Source.Opcode.decap (fun _ _ => Source.Opcode.decap.inj)

theorem opcode_bits (p : Profile) :
    2 ^ ((8*p.n+64)*p.d + 8*p.saltBytes) ≤ Fintype.card (Source.Opcode p) := by
  rw [show (8*p.n+64)*p.d + 8*p.saltBytes = Source.latchWidth p by
    unfold Source.latchWidth
    ring]
  exact opcode_card p

variable {α γ δ : Type}

def states (a : Box α γ) := @Fintype.card a.State a.finite

theorem bind_states [Fintype γ] (a : Box α γ) (b : γ → Box α δ) :
    Fintype.card γ ≤ states (a.bind b) := by
  let _ := (a.bind b).finite
  let f : γ → (a.bind b).State := fun j => Sum.inr ⟨j,(b j).start⟩
  exact Fintype.card_le_of_injective f (fun i j h => congrArg Sigma.fst (Sum.inr.inj h))

theorem bind_arm [Fintype γ] (a : Box α γ) (b : γ → Box α δ) (j : γ) :
    states (b j) ≤ states (a.bind b) := by
  let _ := (b j).finite
  let _ := (a.bind b).finite
  let f : (b j).State → (a.bind b).State := fun s => Sum.inr ⟨j,s⟩
  exact Fintype.card_le_of_injective f (by intro i k h; exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)

theorem bind_first [Fintype γ] (a : Box α γ) (b : γ → Box α δ) :
    states a ≤ states (a.bind b) := by
  let _ := a.finite
  let _ := (a.bind b).finite
  exact Fintype.card_le_of_injective (Sum.inl : a.State → (a.bind b).State) Sum.inl_injective

theorem opcode_bind (a : Box α (Option (Source.Opcode p)))
    (b : Option (Source.Opcode p) → Box α δ) :
    2 ^ Source.latchWidth p + 1 ≤ states (a.bind b) := by
  apply Nat.le_trans _ (bind_states a b)
  rw [Fintype.card_option]
  exact Nat.succ_le_succ (opcode_card p)

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {d : ℕ} {zero : γ}
    {v : ∀ n, X n → List ℕ → Option (Source.Opcode p)}
    {arms : Option (Source.Opcode p) → Layers.Final γ X}

theorem row_select (test : Read input d v)
    (branch : ∀ y, Row input d zero (arms y)) :
    2 ^ Source.latchWidth p + 1 ≤
      states ((Row.select test (arms:=arms) branch).gates.program (α:=Bool)) :=
  opcode_bind test.program (fun y => (branch y).gates.program)

theorem select_arm {f : ∀ n, X n → List ℕ → Bool}
    (test : Read input d f) {g : Bool → Layers.Final γ X}
    (bs : ∀ b, Row input d zero (g b)) :
    states ((bs false).gates.program (α:=Bool)) ≤
      states ((Row.select test (arms:=g) bs).gates.program (α:=Bool)) :=
  bind_arm test.program (fun b => (bs b).gates.program) false

theorem choose_else {f g : Layers.Final γ X} {h : ∀ n, X n → List ℕ → Bool}
    (test : Read input d h) (left : Row input d zero f) (right : Row input d zero g) :
    states (right.gates.program (α:=Bool)) ≤
      states ((Row.choose test left right).gates.program (α:=Bool)) := by
  unfold Row.choose
  exact select_arm test (g:=fun y n x r => if y then f n x r else g n x r) (by
    intro y
    cases y with
    | false => exact right
    | true => exact left)

open Layers (pending pick programReader offset)
variable {pre init last : Layers.Final γ X} {ops : ∀ n, X n → List ℕ → List (Source.Opcode p)}
    {step : ∀ n, X n → List ℕ → ℕ → Source.Opcode p → Layers.Layer γ}

theorem reader (count : Counter input d (fun n x r => (ops n x r).length))
    (fetch : Read input (d+2) (fun n x r => (ops n x r.tail.tail)[offset r]?))
    (first : Row input (d+2) zero (fun n x r => pre n x r.tail.tail))
    (start : Row input (d+2) zero (fun n x r => init n x r.tail.tail))
    (advance : ∀ op, Row input (d+2) zero (fun n x r =>
      step n x r.tail.tail (pending (ops n x r.tail.tail).length r) op))
    (finish : Row input d zero last) :
    2 ^ Source.latchWidth p + 1 ≤ states
      ((programReader (pre:=pre) (init:=init) (ops:=ops) (step:=step)
        count fetch first start advance finish).gate.cell.program (α:=Bool)) := by
  let arms := fun v n x r =>
    pick (step n x (List.tail (List.tail r))) (pending (ops n x r.tail.tail).length r) v
  let branches : ∀ v, Row input (d+2) zero (arms v) := by
    intro v
    cases v with
    | none => exact Row.empty
    | some op => exact advance op
  let i := Counter.reg (input:=input) (d:=d+2) ⟨1,by omega⟩
  let body := Row.select fetch (arms:=arms) branches
  let a := Read.lt i (Counter.const 1)
  let b := Read.lt i (Counter.const 2)
  let inner := Row.choose b start body
  let row := Row.choose a first inner
  let drop : Unit → Box Bool Unit := fun _ => Box.loop (Box.dropStep 1) ()
  let c := Counter.const (input:=input) (d:=d+1) 0
  have h := (row_select fetch (arms:=arms) branches).trans
    ((choose_else b start body).trans (choose_else a first inner))
  exact h.trans ((bind_first row.gates.program drop).trans
    (bind_arm c.program (fun _ => row.gates.program.bind drop) ()))

variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
    [hu : ∀ i, NeZero (U i)] [hc : ∀ i, NeZero (C i)]

theorem selector : 2 ^ Source.latchWidth p + 1 ≤ states
    ((Selector.layers a sz (Selector.complete a sz)).gate.cell.program (α:=Bool)) := by
  unfold Selector.layers
  exact reader _ _ _ _ _ _

theorem loop_start {α γ S : Type} [Fintype S] (b : S → Box α (S ⊕ γ)) (s : S) :
    states (b s) ≤ states (Box.loop b s) := by
  let _ := (b s).finite
  let _ := (Box.loop b s).finite
  let f : (b s).State → (Box.loop b s).State := fun x => ⟨s,x⟩
  exact Fintype.card_le_of_injective f (by intro i k h; exact eq_of_heq (Sigma.mk.inj h).2)

theorem stream : 2 ^ Source.latchWidth p + 1 ≤ states
    (Selector.stream a sz (Selector.complete a sz) false).program := by
  refine Nat.le_trans ?_ (bind_first _ _)
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_first _ _)
  -- The count field of the two concatenations begins with the inverse.
  refine Nat.le_trans ?_ (bind_first _ _)
  -- The forward pass and the inverse have the same length.
  refine Nat.le_trans ?_ (bind_first _ _)
  -- The number of source layers begins with a literal and an offset shift.
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_first _ _)
  -- Accumulate the source length by counting present opcodes.
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (loop_start _ ())
  refine Nat.le_trans ?_ (bind_arm _ _ (some false))
  refine Nat.le_trans ?_ (bind_first _ _)
  exact opcode_bind _ _

theorem program : 2 ^ Source.latchWidth p + 1 ≤ states (Series.program a sz).program := by
  -- Traverse the concatenation to its boot sweep.
  refine Nat.le_trans ?_ (bind_first _ _)
  refine Nat.le_trans ?_ (bind_first _ _)
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  -- The sweep allocates one copy of its loop body.
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (loop_start _ ())
  refine Nat.le_trans ?_ (bind_arm _ _ (some false))
  refine Nat.le_trans ?_ (bind_first _ _)
  -- After binding each address register, follow the body before cleanup.
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_first _ _)
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_first _ _)
  refine Nat.le_trans ?_ (bind_arm _ _ ())
  refine Nat.le_trans ?_ (bind_first _ _)
  -- The forward row is emitted first.
  refine Nat.le_trans ?_ (bind_first _ _)
  exact stream a sz

theorem uniform_states {text : ∀ n, X n → List ℕ → List Bool} (x : Script input 0 text) :
    x.uniform.machine.states = states x.program := rfl

/-- Lower bound on the states of the actual public machine, including
unreachable states, for the given fixed profile. -/
theorem printer : 2 ^ Source.latchWidth p + 1 ≤ (Series.printer a sz).machine.states := by
  rw [Series.printer,uniform_states]
  exact program a sz

theorem space_lower (i : ℕ) (data : List Bool) (t : ℕ) :
    2 ^ Source.latchWidth p + 2 ≤
      ((Series.printer a sz).machine.run i data t).space :=
  (Nat.succ_le_succ (printer a sz)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

/-- The smallest allowed profile still has a 77,760-bit ciphertext
body. The finite profile type makes this a concrete constant. -/
theorem min_latch (p : Profile) : 77760 ≤ Source.latchWidth p := by
  have h : 77760 ≤ 8*(p.n*p.d) + 8*(8*p.d) := by
    cases p with
    | mk level variant generator => cases level <;> norm_num [Profile.n,Profile.d]
  unfold Source.latchWidth
  omega

theorem states_of_le {k : ℕ} (h : k ≤ Source.latchWidth p) :
    2 ^ k + 1 ≤ (Series.printer a sz).machine.states :=
  (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) h) 1).trans
    (printer a sz)

theorem min_states : 2 ^ 77760 + 1 ≤ (Series.printer a sz).machine.states :=
  states_of_le a sz (min_latch p)

end OpcodeSize
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
