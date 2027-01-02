import MatHeaderProgram
import MatHeaderSynthesis

/-! Keep the two oracle ports and the original work bits at the same
positions while reserving the suffix for coherent rotations. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open Physical Physical.HeaderGate
variable {H : Type}

def shift (k : ℕ) : Local H n → Local H (n+k)
  | .x i => .x (Fin.castAdd k i)
  | .cx i j => .cx (Fin.castAdd k i) (Fin.castAdd k j)
  | .ccx i j l => .ccx (Fin.castAdd k i) (Fin.castAdd k j) (Fin.castAdd k l)
  | .had i => .had (Fin.castAdd k i)
  | .t i => .t (Fin.castAdd k i)
  | .tdg i => .tdg (Fin.castAdd k i)
  | .read v i => .read v (Fin.castAdd k i)
  | .swap v w i => .swap v w (Fin.castAdd k i)

theorem shift_ok [Fintype H] (r : Bits k) (op : Local H n) :
    Suffix.Slice r op.run (shift k op).run := by
  cases op with
  | x i => exact Suffix.on_gate r (.flip i)
  | cx i j => exact Suffix.on_gate r (.cx i j)
  | ccx i j l => exact Suffix.on_gate r (.ccx i j l)
  | had i => exact Suffix.on_gate r (.had i)
  | t i => exact Suffix.on_gate r (.t i)
  | tdg i => exact Suffix.on_gate r (.tdg i)
  | read v i =>
    intro s t eq x
    change t (Local.toggle _ (fun y => decide (y.1 = v)) (Suffix.append r x)) =
      s (Local.toggle i (fun y => decide (y.1 = v)) x)
    rw [←eq]
    by_cases h : x.1 = v <;> simp [Local.toggle,Suffix.append,h,Local.flip,Suffix.low,Suffix.replace]
  | swap v w i =>
    intro s t eq x
    change t (Local.swapHeader v w (Fin.castAdd k i) (Suffix.append r x)) =
      s (Local.swapHeader v w i x)
    rw [←eq]
    by_cases h : x.2 i = true <;> simp [Local.swapHeader,Suffix.append,Suffix.low,h]

def pos (i : Fin n) : Fin (width n) := Fin.castAdd (n+3) (Fin.castAdd 2 i)

theorem embed_eq (x : Core H n) :
    embed x = Suffix.append (fun _ : Fin (n+3) => false) (Suffix.append (fun _ : Fin 2 => false) x) := by
  have eq : pair false false = fun _ => false := by funext i; simp [pair]
  simp only [embed,form,pack,packed,merge_eq,eq,Suffix.append]

theorem embed_initial (p : Profile) (n : ℕ) : embed (initial p n) = initial p (width n) := by
  have zero {a b : ℕ} : merge (fun _ : Fin a => false) (fun _ : Fin b => false) = fun _ => false := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  have eq : pair false false = fun _ => false := by funext i; simp [pair]
  simp only [embed,form,pack,packed,initial,eq,zero]

theorem probeBit_ok (x : Register p n) (i : Fin n) :
    embed x ∈ probeBit p (pos i) ↔ x ∈ probeBit p i := by
  rw [probeBit_mem,probeBit_mem]
  simp [embed,form,pack,packed,pos]

def bump : Op p n → Op p (width n)
  | .localGate g => .localGate (shift (n+3) (shift 2 g))
  | .tap j i => .tap j (pos i)
  | .drive s j i => .drive s j (pos i)
  | .shared => .shared
  | .privateHash => .privateHash

theorem bump_ok (h : Tape p) (T : Table p) (op : Op p n) :
    Along embed (Assembly.gate h T op.lower) (Assembly.gate h T (bump op).lower) := by
  intro s t eq x
  cases op with
  | localGate g =>
    let r : Bits (n+3) := fun _ => false
    let z : Bits 2 := fun _ => false
    let v : State (Register p (n+2)) := WithLp.toLp 2 fun i => t (Suffix.append r i)
    have hz (y : Register p n) : v (Suffix.append z y) = s y := by
      rewrite [←eq,embed_eq]
      rfl
    rw [embed_eq]
    exact (shift_ok r (shift 2 g) v t (fun _ => rfl) (Suffix.append z x)).trans
      (shift_ok z g s v hz x)
  | tap j i =>
    change t (Local.toggle (pos i) (fun z => ReplyPin.get z.1 j) (embed x)) =
      s (Local.toggle i (fun z => ReplyPin.get z.1 j) x)
    rw [← eq,embed_eq]
    unfold Local.toggle
    cases b : ReplyPin.get x.1 j <;>
      simp [embed_eq,Suffix.append,Local.flip,pos,Suffix.replace,Suffix.low,b]
  | drive src j i =>
    change t (ReplyPin.drive src j (embed x).1 ((embed x).2 (pos i)),(embed x).2) =
      s (ReplyPin.drive src j x.1 (x.2 i),x.2)
    rw [←eq]
    simp only [embed_eq,Suffix.append,pos,Suffix.low]
  | shared =>
    exact eq (((x.1.1.1,QROM.wordXor x.1.1.2 (publicCode p (Shared.read T x.1.1.1))),x.1.2),x.2)
  | privateHash =>
    exact eq ((x.1.1,x.1.2.1,QROM.wordXor x.1.2.2 (privateCode p (h x.1.2.1))),x.2)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.TwoLevel.Pulse
