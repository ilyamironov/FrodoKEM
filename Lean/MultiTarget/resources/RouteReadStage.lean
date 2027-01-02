import RouteReadBits
import SecurityProofs.Quantum.DecapXorReply

/-! Stage a single measured G₂ query. Retain the full address,
including the G₁ and F tags, and reserve one enable wire. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumSparseStorage.SlotGates QuantumSparseHadamard
open Frodo.KEM (Profile)
open PrivateCoins Rewind Assembly QuantumChallengeCell
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a q : ℕ}

open private QuantumMeasuredParallel.g2 from SecurityProofs.Quantum.MeasuredParallel
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open Source (Wires)
abbrev Msg (p : Profile) := Bits (Figure5QuantumCPA.width p)
abbrev V (p : Profile) := Route.Visible (Derive p) p (8*p.seedSEBytes)

def lower (p : Profile) (i : Fin (8*p.seedSEBytes)) : Fin (Figure5QuantumCPA.width p) :=
  ⟨i.val,by unfold Figure5QuantumCPA.width; omega⟩
def upper (p : Profile) (i : Fin (p.secBytes*8)) : Fin (Figure5QuantumCPA.width p) :=
  ⟨8*p.seedSEBytes+i.val,by unfold Figure5QuantumCPA.width; omega⟩

theorem parts {x y : Msg p} (seed : x ∘ lower p = y ∘ lower p)
    (key : x ∘ upper p = y ∘ upper p) : x = y := by
  funext i
  by_cases h : i.val < 8*p.seedSEBytes
  · exact congrFun seed ⟨i.val,h⟩
  · let j : Fin (p.secBytes*8) := ⟨i.val-8*p.seedSEBytes,by
      have := i.isLt
      unfold Figure5QuantumCPA.width at this
      omega⟩
    have he : upper p j = i := Fin.ext (by simp only [upper,j]; omega)
    rw [←he]
    exact congrFun key j

theorem lower_word (v : Seed p × Field p) :
    g2Word p v ∘ lower p = Cell.digits (coding p v.1) := by
  rw [seed_bits]
  funext i
  change ((Figure5Wire.field v.1 ++ Figure5Wire.field v.2)[i.val]?).getD false = _
  have hi : i.val < (Figure5Wire.field v.1).length := by simp
  rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
  rfl

theorem upper_word (v : Seed p × Field p) :
    g2Word p v ∘ upper p = privateCode p v.2 := by
  funext i
  rw [private_bits]
  change ((Figure5Wire.field v.1 ++ Figure5Wire.field v.2)[8*p.seedSEBytes+i.val]?).getD false = _
  rw [List.getElem?_append_right (by simp),Figure5Wire.field_length,Nat.add_sub_cancel_left]

def tag (p : Profile) (x : Derive p) : Figure5QuantumCPA.Addr p := .inr (.inl x)
def enabled : Figure5QuantumCPA.Addr p → Bool
  | .inr (.inl _) => true
  | _ => false

def g₂ (p : Profile) (w : ℕ) : Port (Derive p) (Seed p × Field p) (Wires p w) :=
  QuantumMeasuredParallel.g2 0

def stage (x : Wires p w) : V p :=
  ((g₂ p w).address x,x.2.2.1,x.2.1 0 ∘ upper p,enabled (x.1 0),x.2.1 0 ∘ lower p)

def retain (x : Wires p w) := (x.1 0,x.2.2.2)

theorem recover (x y : Wires p w) (a : stage x = stage y) (b : retain x = retain y) :
    x = y := by
  simp only [stage,retain,Prod.mk.injEq] at a b
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext a.2.1 b.2))
  · funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact b.1
  · funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact parts a.2.2.2.2 a.2.2.1

def sourcePort (h : Tape p) (w : ℕ) := seedPort (h ∘ tag p) (g₂ p w)
def targetPort (h : Tape p) := seedPort (h ∘ tag p) (Route.paired (Derive p) p (coding p))

theorem move (h : Tape p) (i : Option (Seed p)) (x : Wires p w) :
    stage ((QuantumDecapInstrument.Sequence.update (sourcePort h w) i).symm x) =
    (QuantumDecapInstrument.Sequence.update (targetPort h) i).symm (stage x) := by
  cases i with
  | none => rfl
  | some s =>
    let v := (s,h (tag p ((g₂ p w).address x)))
    let f := fun y : Msg p => (x.1,Function.update x.2.1 0 y,x.2.2)
    let active := fun a : Figure5QuantumCPA.Addr p => (match a with
      | .inr (.inl x) => some x
      | _ => none).isSome
    have prep : (QuantumDecapInstrument.Sequence.update (sourcePort h w) (some s)).symm x =
        if enabled (x.1 0) then f (QROM.wordXor (x.2.1 0) (g2Word p v)) else x := by
      change (x.1,if active (x.1 0) then Function.update x.2.1 0
        (QROM.wordXor (x.2.1 0) (g2Word p v)) else x.2.1,x.2.2) = _
      rcases e : x.1 0 with u|(u|u) <;>
        simp only [enabled,ite_true] <;>
        rfl
    rw [prep]
    change _ = Route.plus (coding p) v (stage x)
    unfold Route.plus stage
    by_cases hon : enabled (x.1 0)
    · simp only [ite_eq_left hon, f,Function.update_self,Prod.mk.injEq]
      exact ⟨rfl,trivial,by rw [←upper_word v]; rfl,hon,by rw [←lower_word v]; rfl⟩
    · simp only [ite_eq_right hon]

theorem stays (h : Tape p) (i : Option (Seed p)) (x : Wires p w) :
    retain ((QuantumDecapInstrument.Sequence.update (sourcePort h w) i).symm x) =
    retain x := by cases i <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
