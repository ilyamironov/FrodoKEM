import WideCostBlocks

/-! A size-sensitive comparison that can vary the profile. The bounds
below use the price of the actual original pass, avoiding a worst-case
controller budget for each opcode. This comparison does not assume a
uniform procedure for generating the original pass. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

private theorem positive (x : Op p w) (q : ℕ) : 1 ≤ x.physical q := by
  cases x with
  | localGate g =>
    cases g <;> simp only [Op.physical,Local.gates,localRate] <;> omega
  | privateHash =>
    have h : 0 < p.secBytes := by
      unfold Profile.secBytes Profile.b
      cases p.level <;> decide
    rw [Op.physical]
    omega
  | _ => exact Nat.le_refl 1

private theorem length_price (xs : List (Op p w)) (q : ℕ) :
    xs.length + 1 ≤ blockPhysical q xs := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    simp only [blockPhysical,List.map_cons,List.sum_cons,List.length_cons] at *
    have h := positive x q
    omega

private theorem segment_price (s : Segment p w) (q : ℕ) : s.size+1 ≤ s.physical q := by
  have x := length_price s.pre q
  have y := length_price s.test q
  have z := length_price s.post q
  unfold Segment.size Segment.physical
  omega

theorem size_price (L : Assembler.Listing p w) (q : ℕ) :
    Assembler.size L + 1 ≤ L.passGates q := by
  have sum (xs : List (Segment p (w+1))) :
      (xs.map (fun s => s.size+1)).sum ≤ (xs.map (Segment.physical q)).sum := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons a xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (segment_price a _) ih
  have x := length_price L.boot q
  have y := length_price L.tail q
  have z := sum L.probes
  unfold Assembler.size Assembler.Listing.passGates
  omega

open Routed (listing Pieces)

/-- Bytes are never substituted for bits. Both literal header fields
appear once per serialized token, including every cursor movement. -/
theorem tape_bits (b : Pieces p w) (d t q : ℕ) :
    (Demand.Binary.encode (Routed.emit (pieces b) d t)).length ≤
      (3*span p (w+1)+6) * (portWidth p + 4*(listing b d t).passGates q) *
        (23+2*portWidth p) := by
  rw [Demand.Binary.encoded_size]
  exact Nat.mul_le_mul_right _ ((Assembler.emit_le _).trans
    (Nat.mul_le_mul_left _ ((size_price _ q).trans (pass_price b d t q))))

section
variable {P : ℕ → Profile} {W D T Q J : ℕ → ℕ}
    (B : ∀ i, Pieces (P i) (W i))

private theorem span_poly (hp : Poly fun i => portWidth (P i)) (hw : Poly W) :
    Poly (fun i => span (P i) (W i+1)) :=
  (hp.add (hw.add (Poly.const 1))).add (hp.add (Poly.const 2))

/-- The primitive price on the right is the old machine at the *same*
coin capacity and iteration count. If the old pass contains an exhaustive
bank, its cost remains in that hypothesis. No bound on the number of
source clock ticks or alternatives is required for this implication. -/
theorem diagonal (hp : Poly fun i => portWidth (P i)) (hw : Poly W) (hj : Poly J)
    (h : Poly fun i => physical (W i) (T i) (Q i) (J i) (Routed.emit (B i) (D i) (T i))) :
    (Poly fun i => physical (span (P i) (W i+1)) (T i) (Q i) (J i)
      (Routed.emit (pieces (B i)) (D i) (T i))) ∧
    (Poly fun i => (Demand.Binary.encode (Routed.emit (pieces (B i)) (D i) (T i))).length) := by
  have hpass : Poly fun i => (listing (B i) (D i) (T i)).passGates (Q i) := by
    apply h.of_le
    intro i
    rw [Routed.emit,Assembler.physical_emit]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  have hs := span_poly hp hw
  have one := Poly.const 1
  have two := Poly.const 2
  have four := Poly.const 4
  have six := Poly.const 6
  have fixed := (((two.mul hj).add one).mul hp).add
    (hj.mul ((six.mul (hp.add (hs.add one))).add (Poly.const 12)))
  have words := (((Poly.const 3).mul hs).add six).mul (hp.add (four.mul hpass))
  exact ⟨((four.mul h).add fixed).of_le fun i => tape_price _ _ _ _ _,
    (words.mul ((Poly.const 23).add (two.mul hp))).of_le fun i => tape_bits _ _ _ (Q i)⟩

end
end
end Frodo.Security.SeedOnly.UniformGate.Wide
