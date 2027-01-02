import PulsePad

/-! Reuse the comparison workspace in a larger joint register. Prefix
extension is a literal renumbering of gates, with no semantic cost. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Physical.Suffix Physical.HeaderGate Routed.Joint Routed.Joint.Switch
local notation "exec" => Structural.Control.chain
variable {m r K : ℕ}

def zeroPadded (x : Bits n) (i : ℕ) : Bool := if h : i < n then x ⟨i,h⟩ else false

theorem padded_concat (x : Bits n) (y : Bits m) (i : ℕ) :
    zeroPadded (concat (x,y)) i =
      if i < n then zeroPadded x i else zeroPadded y (i-n) := by
  unfold zeroPadded
  by_cases lo : i < n
  · rw [ite_eq_left lo,dite_eq_left lo,dite_eq_left (by omega)]
    exact low x y ⟨i,lo⟩
  · rw [ite_eq_right lo]
    by_cases hi : i < n+m
    · rw [dite_eq_left hi,dite_eq_left (by omega)]
      have e : (⟨i,hi⟩ : Fin (n+m)) = Fin.natAdd n (⟨i-n,by omega⟩ : Fin m) := by
        apply Fin.ext; simp; omega
      rw [e,high]
    · rw [dite_eq_right hi,dite_eq_right (by omega)]

theorem padded_blank (i : ℕ) : zeroPadded (fun _ : Fin m => false) i = false := by
  simp [zeroPadded]

theorem padded_append (x : Bits n) (i : ℕ) :
    zeroPadded (concat (x,fun _ : Fin m => false)) i = zeroPadded x i := by
  rw [padded_concat,padded_blank]
  split
  · rfl
  · rename_i h; simp [zeroPadded,h]

theorem same_tail (x : Bits n) (y : Bits m) (z : Bits r) (i : ℕ)
    (h : zeroPadded y (i-n) = zeroPadded z (i-n)) :
    zeroPadded (concat (x,y)) i = zeroPadded (concat (x,z)) i := by
  rw [padded_concat,padded_concat,h]

theorem grow_bits (h : Tape p) (T : Table p)
    (x : Physical.Label p w (2*q)) (i : ℕ) :
    zeroPadded (Detect.extend (rawFrame h T w q k x)).2 i =
      zeroPadded (rawFrame h T w q K x).2 i := by
  simp only [Detect.extend,append,padded_append]
  simp only [rawFrame,Fetch.view,Equiv.coe_fn_mk,baseLayout,Physical.layout,
    Physical.label,Physical.extras]
  apply same_tail
  apply same_tail
  rw [padded_append, padded_append]
  apply same_tail
  apply same_tail
  apply same_tail
  rw [padded_append, padded_append]

def extendLE (le : n ≤ m) : Fin n ↪ Fin m :=
  ⟨Fin.castLE le, by intro i j h; exact Fin.ext (congrArg (@Fin.val m) h)⟩

theorem embed_padded (le : n ≤ m) (x : Register p n) (y : Register p m)
    (header : y.1 = x.1) (padded : ∀ i, zeroPadded x.2 i = zeroPadded y.2 i) :
    Placement.put (extendLE le) (fun _ => false) x = y := by
  apply Placement.put_eq
  · exact header.symm
  · intro i
    have e := padded i.val
    rw [zeroPadded,dite_eq_left i.isLt,zeroPadded,dite_eq_left (i.isLt.trans_le le)] at e
    exact e
  · intro i off
    have hn : ¬i.val < n := fun h => off ⟨i.val,h⟩ rfl
    have e := padded i.val
    rw [zeroPadded,dite_eq_right hn,zeroPadded,dite_eq_left i.isLt] at e
    exact e

def growCode (hk : k + (rawWidth p w q k + 4) ≤ K) (gs : Pad p (rawWidth p w q k)) :
    {ys : List (Local (Header p) (rawWidth p w q K)) // ys.length = gs.length ∧
      ∀ (h : Tape p) (T : Table p) (U : Unitary (Physical.Label p w (2*q))),
      Along (fun x => Detect.extend (rawFrame h T w q k x)) U (exec gs) →
      Along (rawFrame h T w q K) U (exec ys)} := by
  have le : Routed.Joint.reserve (rawWidth p w q k) ≤ rawWidth p w q K := by
    unfold Routed.Joint.reserve rawWidth innerWidth Physical.extra at *
    omega
  refine ⟨gs.map (Placement.wire (extendLE le)),List.length_map _,fun h T U ok => ?_⟩
  have eq : rawFrame h T w q K =
      Placement.put (extendLE le) (fun _ => false) ∘
        (fun x => Detect.extend (rawFrame h T w q k x)) := by
    funext x
    exact (embed_padded le _ _ rfl (grow_bits h T x)).symm
  rw [eq]
  exact Structural.Control.nest ok (widen _ _ _)

theorem grow (hk : k + (rawWidth p w q k + 4) ≤ K) (gs : Pad p (rawWidth p w q k)) :
    ∃ ys : List (Local (Header p) (rawWidth p w q K)), ys.length = gs.length ∧
      ∀ (h : Tape p) (T : Table p) (U : Unitary (Physical.Label p w (2*q))),
      Along (fun x => Detect.extend (rawFrame h T w q k x)) U (exec gs) →
      Along (rawFrame h T w q K) U (exec ys) :=
  ⟨(growCode hk gs).val, (growCode hk gs).property⟩

end
end Frodo.Security.SeedOnly.UniformGate.Stage
