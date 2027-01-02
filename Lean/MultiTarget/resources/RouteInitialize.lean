import RouteBoundary

/-! The initial source is a basis state, so the entire measured history
starts in the zero encoding. No state-dependent preparation is required. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

section
open QuantumChallengeCell
variable {Z D Y M : Type} [Fintype Z] [Fintype D] [Fintype Y] [Fintype M]
attribute [local instance 2000] Classical.typeDecidableEq
theorem single_blank [di : DecidableEq Z] (y : Y) (m : M) (z : Z) (d : D) (n : ℕ) :
    Control.blank y (Branch.put m (Prep.bankState d (@EuclideanSpace.single Z ℂ _ di z 1))) n =
      EuclideanSpace.single (Prep.start y (m,z,d) n) 1 := by
  rw [Subsingleton.elim di (Classical.typeDecidableEq Z),Prep.blank_expand,Finset.sum_eq_single z]
  · simp
  · intro i _ ne; simp [ne]
  · simp
end

open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

abbrev innerWidth (p : Profile) (w q k : ℕ) :=
  Source.Translate.width p w + Physical.extra p w (QuantumSparseStorage.SlotGates.addressWidth p) (2*(q+q)+Fintype.card (Derive p)) (2*q) k

abbrev lastWire (p : Profile) (w q k : ℕ) := widthLast p (innerWidth p w q k)

def baseLayout (p : Profile) [LinearOrder (Derive p)] (w q k : ℕ) (hn : n ≤ 2*q) :
    Layout (Physical.cost p w n) (2*(q+q)) (Register p (innerWidth p w q k+1)) :=
  let e := Physical.layout (canonical p) (2*(q+q)+Fintype.card (Derive p)) _ k (Classical.arbitrary (Field p))
    (Physical.emptyEntry p w) hn
  ⟨e.label,fun i j hi hj => e.faithful i j (hi.trans (Nat.le_add_right _ _)) (hj.trans (Nat.le_add_right _ _))⟩

def frame (h : Tape p) (T : Table p) (w q k : ℕ) (hn : n ≤ 2*q) :=
  bundle h T (baseLayout p w q k hn)

theorem initialized (h : Tape p) (T : Table p) (w q k : ℕ) (hn : n ≤ 2*q) :
    prepared (gate h T (block (launch p (innerWidth p w q k)))) (initial p _) =
    (frame h T w q k hn).pack
      (Control.blank (Physical.emptyEntry p w)
        (Branch.put (Classical.arbitrary (Field p))
        (emptyInit (EuclideanSpace.single (Source.blank p w false) 1))) n) := by
  rw [← Prep.bank_empty]
  refine Eq.trans ?_ (congrArg (frame h T w q k hn).pack (single_blank (Physical.emptyEntry p w) (Classical.arbitrary (Field p)) (Source.blank p w false) (fun _ => none : DB (Derive p) (Seed p)) n).symm)
  exact launch_ok h T (baseLayout p w q k hn) _ (start_blank w (canonical p) (2*(q+q)+Fintype.card (Derive p)) k (Classical.arbitrary (Field p)) (Physical.emptyEntry p w) hn)

theorem wires_poly (p : Profile) {w q k : ℕ → ℕ}
    (hw : Poly w) (ht : Poly q) (hk : Poly k) :
    Poly (fun i => lastWire p (w i) (q i) (k i)) := by
  apply size_poly
  have h := allocated_poly p hw (Poly.const (QuantumSparseStorage.SlotGates.addressWidth p))
    (((Poly.const 2).mul (ht.add ht)).add (Poly.const (Fintype.card (Derive p)))) ((Poly.const 2).mul ht) hk
  exact h.of_le fun _ => Nat.le_succ _

open private MatrixOracle.Circuit.resize_size from MatPhysicalSize
open private MatrixOracle.Circuit.resize_price MatrixOracle.Circuit.inspect_price from MatPhysicalCost

theorem launch_length (p : Profile) (w : ℕ) :
    (launch p w).length ≤ MatrixOracle.Circuit.bootBound p (MatrixOracle.slots p) :=
  MatrixOracle.Circuit.resize_size _ _ _ (by unfold Fetch.space; omega)

theorem launch_calls (p : Profile) (w v x : ℕ) :
    (block (launch p w)).weighted v x 0 =
      MatrixOracle.Circuit.privateReads p * v + MatrixOracle.Circuit.expansionReads p * x :=
  MatrixOracle.Circuit.resize_price _ _ _ (by unfold widthLast; omega) _ _

theorem check_calls (E : Loader.Mem p → Finset (Register p (w+1))) (v x : ℕ) :
    (block (check E)).weighted v x 0 = 0 :=
  MatrixOracle.Circuit.inspect_price (MatrixOracle.index p) E v x

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
