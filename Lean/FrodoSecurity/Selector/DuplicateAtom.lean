import SecurityProofs.Figure5.ExpansionAtomProfile

/-!
The actual key-noise buffer gives B = AS + E.  Transposing B puts the
key-error block in the shape used by the existing ciphertext atom proof.
The two public matrices may be identical.
-/
namespace Frodo.Security.Figure5KeyAtom
open Frodo Ietf AdaptiveNoise SampleBudget Spreadness HonestBytes
open Figure5Expansion Figure5ExpansionAtom Figure5Profile
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

open private tuple tuple_map key_law blocks pair packK from SecurityProofs.Correctness.HonestBytes
open private Figure5ExpansionAtom.residual from SecurityProofs.Figure5.ExpansionAtom
open private Figure5ExpansionAtom.equal_mass from SecurityProofs.Figure5.ExpansionAtomTable

local instance (p : KEM.Profile) : CommRing (R p) := Fin.instCommRing (2 ^ p.d)

def transposedProduct (p : KEM.Profile) (a : A p) (s : Mat p) : Mat p :=
  let st : Algebraic.Mat p.d p.n 8 := fun i j => s j i
  fun j i => (a * st) i j

section
set_option allowUnsafeReducibility true in
attribute [local reducible] Algebraic.Mat

def response (p : KEM.Profile) (a : A p) (k : slots p.n .key → R p) : Mat p :=
  fun j i => transposedProduct p a (fun v h => k (keyS h v)) j i + k (keyE i j)

def responseBytes (p : KEM.Profile) (a : A p) (buf : Row p .key) : Mat p :=
  response p a (fun i => (readSlots p .key buf i : R p))

/-- Uniform bytes give a point-mass bound on the whole public response,
for every fixed matrix, by conditioning on the secret and exposing E. -/
theorem fresh_response (p : KEM.Profile) (a : A p) (b : Mat p) :
    ((SeededEncryption.coins _).map (responseBytes p a)) b ≤
      ((2:ℝ≥0∞)^gamma (SamplerLaw.level p))⁻¹ := by
  let ν := (signedLaw p).map (Int.castRingHom (R p))
  have law : (SeededEncryption.coins _).map (responseBytes p a) =
      (tuple ν p.n .key).map (response p a) := by
    unfold responseBytes
    rw [show tuple ν p.n .key = (tuple (signedLaw p) p.n .key).map (fun k i => (k i : R p))
      from (tuple_map (signedLaw p) (Int.castRingHom (R p)) p.n .key).symm]
    rw [show tuple (signedLaw p) p.n .key = _ from (ideal_buffer_law p .key).symm]
    simp only [PMF.map_comp]; rfl
  rw [law,key_law]
  simp only [pair,PMF.map_bind,PMF.map_comp,Function.comp_def]
  change ((blocks ν p.n).bind fun s : Mat p =>
    (blocks ν p.n).map (fun e : Mat p => transposedProduct p a s + e)) b ≤ _
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' s, blocks ν p.n s * (((2:ℝ≥0∞)^gamma (SamplerLaw.level p))⁻¹) :=
      tsum_le_tsum fun s => mul_le_mul_left' (Figure5ExpansionAtom.residual p (transposedProduct p a s) b) _
    _ = _ := by rw [ENNReal.tsum_mul_right,(blocks ν p.n).tsum_coe,one_mul]

end

def blockAtKey (p : KEM.Profile) (base : Primitives) (T : Table p)
    (r : Seed p) (z : Bytes 16) : Mat p :=
  let o := AlgebraicIetf.ops p base
  responseBytes p (o.gen (o.matrixSeed z)) (T .key r)

def view (p : KEM.Profile) (pk : Pub p) : Mat p := fun j i => pk.B i j

/-- The observed block is the transpose of the actual public-key field. -/
theorem view_actual (p : KEM.Profile) (base : Primitives) (T : Table p)
    (r : Seed p) (z : Bytes 16) :
    let o := AlgebraicIetf.ops p (primitives p base T)
    view p (Algebraic.pkeKeygen o (o.matrixSeed z) r).1 = blockAtKey p base T r z := by
  intro o
  let a := (AlgebraicIetf.ops p base).matrixSeed z
  change (fun j i => (o.gen (o.matrixSeed z) * (o.keyNoise r).1 + (o.keyNoise r).2) i j) = _
  rw [show o.matrixSeed z = a from master_seed p base T z,
      show o.gen a = (AlgebraicIetf.ops p base).gen a from
        congrArg AlgebraicIetf.ofWords (matrix p base T a),
      keyNoise_rows, sampled_table]
  rfl

/-- Two different key-expansion labels use independent rows even if the
two matrix seeds coincide. The proof also works at different matrices. -/
theorem distinct_key_collision (p : KEM.Profile) (base : Primitives)
    (r t : Seed p) (ne : r ≠ t) (z y : Bytes 16) :
    (tableLaw p).toOuterMeasure {T | blockAtKey p base T r z = blockAtKey p base T t y} ≤
      ((2:ℝ≥0∞)^gamma (SamplerLaw.level p))⁻¹ := by
  let o := AlgebraicIetf.ops p base
  let c := fun (s : Bytes 16) => responseBytes p (o.gen (o.matrixSeed s))
  let eq := fun (x v : Row p .key) => decide (c z x = c y v)
  have event :
      (tableLaw p).toOuterMeasure {T | blockAtKey p base T r z = blockAtKey p base T t y} =
      ((tableLaw p).map (fun T => eq (T .key r) (T .key t))) true := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    apply congrArg _; ext T; simp [eq,blockAtKey,c,o]
  rw [event,distinct_rows p .key .key r t (fun h => ne (congrArg Prod.snd h)) eq,
    FailureLaw.mix, PMF.bind_apply]
  let rows := SeededEncryption.coins (2*Fintype.card (slots p.n .key))
  change (∑' x, rows x * (rows.map (eq x)) true) ≤ _
  calc
    _ ≤ ∑' x, rows x * (((2:ℝ≥0∞)^gamma (SamplerLaw.level p))⁻¹) := by
      apply tsum_le_tsum; intro x; apply mul_le_mul_left'
      have same := Figure5ExpansionAtom.equal_mass (rows.map (c y)) (c z x)
      rw [PMF.map_comp] at same
      exact same.le.trans (fresh_response p _ _)
    _ = _ := by rw [ENNReal.tsum_mul_right,rows.tsum_coe,one_mul]

end
end Frodo.Security.Figure5KeyAtom
