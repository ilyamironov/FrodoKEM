import StageApply
import DirectLine

/-! The actual tape emitted by the source generator determines a single
readout. The same width and bounds serve every probe and final decision. -/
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

open Hardware Routed.Joint QuantumSparseStorage.SlotGates Control.Structural

theorem staging_poly {W U C N T : ℕ → ℕ} (p : Profile) (hw : Poly W) (hu : Poly U)
    (hc : Poly C) (hn : Poly N) (ht : Poly T) :
    Poly fun i => staging p (W i) (U i) (C i) (N i) (T i) :=
  ((Poly.const 2).mul (prepareSize_poly p hu hc)).add (inputs_poly p hw hu hc hn ht)

variable {users work : ℕ → ℕ} (a : Source.Family p users work)
  (l : ℕ) [NeZero (users l)] (cap : ℕ)
  (z : Packet p (users l) cap) (i : Option ℕ)

abbrev need := room p (work l) (users l) cap (2*a.uniform.time l) (a.uniform.time l)

def testTime := time p (work l) (users l) cap (2*a.uniform.time l) (a.uniform.time l)
    + Fintype.card (Header p)

theorem test_poly {caps : ℕ → ℕ} (hu : Poly users) (hc : Poly caps) :
    (Poly fun j => need a j (caps j)) ∧ Poly fun j => testTime a j (caps j) := by
  obtain ⟨s,t⟩ := resources p a.width_poly hu hc ((Poly.const 2).mul a.uniform.polynomial)
    a.uniform.polynomial
  exact ⟨s,t.add (Poly.const _)⟩

def reader :=
  compileRead (users l) cap (2*a.uniform.time l) (empty p (work l)) i
    (Source.Adaptive.Readout.output a l z.1.keys)

variable (k : ℕ) (hk : need a l cap ≤ k)

include hk in
theorem enough :
    Fintype.card (Header p) + (stage z (blank p) (reader a l cap z i)).bits ≤ k :=
  (bounds (H:=2*a.uniform.time l) z (blank p) (empty p (work l)) i _
    (output_le a l z.1.keys)).1.trans hk

def tests : List (Op p (lastWire p (work l) (a.uniform.time l) k+1)) :=
  applyDevice z (reader a l cap z i) (enough a l cap z i k hk)

theorem tests_length : (tests a l cap z i k hk).length ≤ testTime a l cap :=
  (applyDevice_length z (reader a l cap z i) (enough a l cap z i k hk)).trans
    (Nat.add_le_add_right (bounds (H:=2*a.uniform.time l) z (blank p) (empty p (work l))
      i _ (output_le a l z.1.keys)).2 _)

theorem tests_local (g) (hg : g ∈ tests a l cap z i k hk) : ∃ t, g = Op.localGate t :=
  applyDevice_local z (reader a l cap z i) (enough a l cap z i k hk) g hg

theorem tests_physical (r : ℕ) :
    blockPhysical r (tests a l cap z i k hk) ≤ testTime a l cap * localRate (portWidth p) + 1 :=
  (applyDevice_physical z (reader a l cap z i) (enough a l cap z i k hk) r).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (tests_length a l cap z i k hk)) _)

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable [NeZero cap] (base : Ietf.Primitives) (h : Tape p) (T : Table p)

include base in
theorem generated_fit :
    ∃ r, (programs a l cap z h T).tree.Fits (programs a l cap z h T).height
      (a.uniform.time l + a.uniform.time l) r := by
  have f := Source.Adaptive.bounded a l base cap z.1.keys T (splitTape p h).1
  have g := Source.Adaptive.paired a l cap z.1.keys T (splitTape p h).1
  rw [Source.Adaptive.generated] at f g
  exact ⟨_,Branch.Tree.lower_fits _ (blank p)
    (Transport.fits (context z h T) g [] f le_rfl)⟩

include base in
theorem tests_ok (x : Physical.Label p (work l) (programs a l cap z h T).height)
    (y) (hy : prepared (Assembly.gate h T (block (tests a l cap z i k hk)))
      ((frame h T (work l) (a.uniform.time l) k (programs a l cap z h T).fits).label x) y ≠ 0) :
    y ∈ probeBit p (Routed.Joint.output p (innerWidth p (work l) (a.uniform.time l) k)) ↔
      test z.1.candidate (programs a l cap z h T).tree (programs a l cap z h T).height i x := by
  let r := programs a l cap z h T
  have pull := applyDevice_ok z (reader a l cap z i) (enough a l cap z i k hk) h T r.fits x
  obtain ⟨_,fit⟩ := generated_fit a l cap z base h T
  rw [Direct.column _ _ _ pull y hy,probeBit_mem]
  simp only [flipOut,Function.update_self,output_zero,Bool.false_xor]
  exact (generated_ok (blank p) T (splitTape p h).1 a l z.1.keys (context z h T)
    z.1.candidate (empty p (work l)) i (pad (empty p (work l)) r.height (2*a.uniform.time l) x)).trans
      (test_pad _ _ _ fit r.fits x i)

end
end Frodo.Security.SeedOnly.UniformGate.Stage
