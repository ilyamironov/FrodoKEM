import WideReadRun
import PackedShadowCost
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware Structural.Control StructPort.Route
open QuantumChallengeCell QuantumLimitedBitCost Figure5LimitedEncoding
variable {z : Packet p u c} (d : Layout z w n) (h : Tape p) (T : Table p) {q : ℕ}

def run (G : Unitary (Register p n)) :=
  ((Assembly.gate h T (block (prefixOps d))).trans G).trans
    (Assembly.gate h T (block (suffixOps d)))

def timeBound (p : Profile) (w u c q : ℕ) :=
  78 * addressCost p u + queryWork q (A p) + 78 * checkCost p w u c + 2

def wireBound (p : Profile) (w u c : ℕ) :=
  pinCount p w u + (A p + (3 * addressCost p u + 2 + (3 * checkCost p w u c + 2))) + 1

theorem physical_cost (coin : Coins p q) (x : Bits (A p)) (y : Bits (PackedDetector.F p)) :
    blockPhysical q (prefixOps d) + (WidePort.machine coin x y).2 +
      blockPhysical q (suffixOps d) ≤ timeBound p w u c q := by
  have hq := (query_cost p w u).1
  have hc := (check_cost z w).1
  have lq := (query p w u).length (first d) (Header p)
  have lc := (check z w).length (second d) (Header p)
  have horner := (WidePort.measured coin x y).2
  have price := (WidePort.physical (bus d) coin (initial p n) 0).2.2.2.1
  rw [(WidePort.measured ..).2] at price
  rw [prefixOps,suffixOps,physical_eq,physical_eq,
    price_eq ((query p w u).plain (first d) _),price_eq ((check z w).plain (second d) _)]
  unfold timeBound A
  omega

theorem physical_space (z : Packet p u c) (w : ℕ) :
    width z w + 1 ≤ wireBound p w u c := by
  have hq := (query_cost p w u).2
  have hc := (check_cost z w).2
  unfold width wireBound
  omega

variable (x : Packed.Decision p w u) (l r : Bool) (b : Bits (w+1)) (s : Register p n)

def result :=
  Hardware.add d.dst (received d h x s)
    (fun _ => (detector z).eval (chosen z h T l r b x))

theorem perform (clean : ∀ i, s.2 (d.tmp i) = false)
    (input : s.2 ∘ d.src = sent (z:=z) h T x l r b)
    (G : Unitary (Register p n)) (respond : ∀ ψ, G ψ (received d h x s) = ψ (issued d h x s))
    (ψ : State (Register p n)) : run d h T G ψ (result d h T x l r b s) = ψ s := by
  exact (test_ok d h T x l r b s clean input _).trans
    ((respond _).trans (issue_ok d h T x l r b s clean input _))

theorem observed (blank : s.2 (d.dst ()) = false) :
    (result d h T x l r b s).2 (d.dst ()) =
      (detector z).eval (chosen z h T l r b x) := by
  rw [result,Hardware.add,here]
  have addr (j) : (bus d).addr j ≠ d.dst () := Ne.symm (d.far _ _)
  rw [preserved d h x s _ (d.apart ()) addr,blank,Bool.false_xor]

open scoped InnerProductSpace
theorem prepared_ok (clean : ∀ i, s.2 (d.tmp i) = false)
    (input : s.2 ∘ d.src = sent (z:=z) h T x l r b)
    (G : Unitary (Register p n)) (respond : ∀ ψ, G ψ (received d h x s) = ψ (issued d h x s)) :
    prepared (run d h T G) s = Loader.vector (result d h T x l r b s) := by
  let U := run d h T G
  have eq (v : State (Register p n)) :
      inner ℂ (U (Loader.vector s)) v =
        inner ℂ (Loader.vector (result d h T x l r b s)) v := by
    obtain ⟨ψ,rfl⟩ := U.surjective v
    rw [U.inner_map_map]
    simp only [Loader.vector, EuclideanSpace.inner_single_left,map_one,one_mul]
    exact (perform d h T x l r b s clean input G respond ψ).symm
  exact ext_inner_right ℂ eq

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {users work : ℕ → ℕ} (a : Family p users work) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap]
    (v : Packet p (users j) cap)

def decision (idx : Option ℕ) (y : Physical.Label p (work j) k) :=
  Packed.select (Packed.rows v) (Readout.output a j v.1.keys) idx y

def loadPins (idx : Option ℕ) (y : Physical.Label p (work j) k) :=
  let t := Control.visible _ _ k y
  sent (z:=v) h T (decision a j cap v idx y)
    (mark (Stage.context v h T) v.1.candidate (laneLabels (t.2.1.1 0)))
    (decide (t.1 ≠ Classical.arbitrary _)) t.2.1.2.2.2

theorem column (idx : Option ℕ) (y : Physical.Label p (work j) k)
    (lay : Layout v (work j) n)
    (clean : ∀ i, s.2 (lay.tmp i) = false)
    (input : s.2 ∘ lay.src = loadPins h T a j cap v idx y)
    (blank : s.2 (lay.dst ()) = false)
    (out : Register p n)
    (hy : prepared (run lay h T (WidePort.tapeGate (bus lay) h)) s out ≠ 0) :
    out.2 (lay.dst ()) = true ↔
      Control.Structural.test v.1.candidate (Joint.programs a j cap v h T).tree k idx y := by
  unfold loadPins at input
  have eq := prepared_ok lay h T _ _ _ _ s clean input _
    (query_ok lay h T _ _ _ _ s clean input)
  rw [eq] at hy
  have unique (q : Register p n) (he : Loader.vector q out ≠ 0) : out = q := by
    by_contra ne
    exact he (by simp [Loader.vector,ne])
  have yy := unique _ hy
  rw [yy,observed _ _ _ _ _ _ _ _ blank,detector_ok]
  exact Packed.checked_iff a j cap v h T _ idx y

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
