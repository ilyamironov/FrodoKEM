import StageTests

/-! Join the public launch, clocked source transitions and the staged
event circuits. The only component needed to instantiate the lowering is
a family of tick operations correct on the joint frame. -/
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
open Routed
open Routed.Joint (frame programs lastWire innerWidth stepsType ColumnsAt launch)
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
  (l : ℕ) [NeZero (users l)] (cap : ℕ) [NeZero cap]
  (k : ℕ) (hk : need a l cap ≤ k)

abbrev Steps := Packet p (users l) cap → stepsType p (work l) (a.uniform.time l) k

variable (steps : Steps a l cap k)

def Columns := ∀ z h T, ColumnsAt (programs a l cap z) k h T (steps z)
abbrev width := lastWire p (work l) (a.uniform.time l) k

def pieces (z : Packet p (users l) cap) : Pieces p (width a l k) where
  start := launch p (innerWidth p (work l) (a.uniform.time l) k)
  step := steps z
  read i := tests a l cap z i k hk
  out _ := Joint.output p (innerWidth p (work l) (a.uniform.time l) k)

variable (col : Columns a l cap k steps)
include col

theorem elementary (z : Packet p (users l) cap) (base : Ietf.Primitives) (h : Tape p) (T : Table p) :
    let r := programs a l cap z h T
    let t := a.uniform.time l
    Elementary (frame h T (work l) t k r.fits) h T z.1.candidate r.tree
      (Branch.put (blank p) (emptyInit (EuclideanSpace.single (Source.blank p (work l) false) 1)))
      (pieces a l cap k hk steps z) (t+t) (4*t) (Physical.emptyEntry p (work l)) := by
  intro r t
  exact ⟨Joint.initialized h T (work l) t k r.fits, col z h T,
    fun i x _ => tests_ok a l cap z (i.map Fin.val) k hk base h T x⟩

theorem lowering (z : Packet p (users l) cap) (base : Ietf.Primitives) (h : Tape p) (T : Table p) :
    let rs := splitTape p h
    let g := rs.1
    let v := z.1
    let t := Wire.emit g (Parallel.compile ((a.strategy l T).play v.keys)) (Hist.empty (limit:=cap))
    let aux : Shared.Coins p (users l) cap := (rs.2.1,rs.2.2,v.pads)
    Lowered (g ∘ v.keys) v.fallback (MatrixOracle.reencrypt z.2 v.keys g T)
      TwoMarks.pad t ((a.strategy l T).initial v.keys) v.salt aux v.body h T v.candidate
      (pieces a l cap k hk steps z) (a.uniform.time l) (depth a l) :=
  ⟨frame h T (work l) (a.uniform.time l) k (programs a l cap z h T).fits,
    elementary a l cap k hk steps col z base h T⟩

theorem registered (v : Wire.PublicData p (users l) cap) (base : Ietf.Primitives)
    (g : G₁ p) (aux : Shared.Coins p (users l) cap) (padEq : v.pads = aux.2.2) (T : Table p) :
    let t := Wire.emit g (Parallel.compile ((a.strategy l T).play v.keys)) (Hist.empty (limit:=cap))
    let enc := fun x => (pke p (primitives p base T)).encrypt (v.keys (digestOwner p (g ∘ v.keys) x))
    Lowered (g ∘ v.keys) v.fallback enc TwoMarks.pad t ((a.strategy l T).initial v.keys)
      v.salt aux v.body ((splitTape p).symm (g,aux.1,aux.2.1)) T v.candidate
      (pieces a l cap k hk steps (v,MatrixOracle.registered (ofBase p base) v.keys))
      (a.uniform.time l) (depth a l) := by
  have ok := lowering a l cap k hk steps col (v,MatrixOracle.registered (ofBase p base) v.keys)
    base ((splitTape p).symm (g,aux.1,aux.2.1)) T
  rw [Equiv.apply_symm_apply] at ok
  dsimp only at ok
  rw [MatrixOracle.reencrypt_eq,padEq] at ok
  exact ok

def stream (z : Packet p (users l) cap) : List (Token p) :=
  Routed.emit (pieces a l cap k hk steps z) (depth a l) (probes a l)

def parsed (A : MatrixOracle.Oracle p) (v : Wire.PublicData p (users l) cap) :=
  parse (width a l k) (stream a l cap k hk steps (v,MatrixOracle.registered A v.keys))

theorem refines (base : Ietf.Primitives) :
    Refines (parsed a l cap k hk steps (ofBase p base)) base (a.strategy l)
      (a.uniform.time l) (a.uniform.time l) (a.uniform.time l) (a.fit l) := by
  intro v s aux body m
  let z : Wire.PublicData p (users l) cap :=
    ⟨fun j => (v (j,0)).1,fun j => (v (j,0)).2.2.2,s,aux.2.2,body,m⟩
  have checks := registered a l cap k hk steps col z base (v (0,0)).2.2.1 aux rfl (v (0,0)).2.1
  dsimp only at checks ⊢
  exact Routed.columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Source.Adaptive.timed_generated a l cap _ _ _) checks

theorem monitor {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base l (parsed a l cap k hk steps) :=
  fun x => refines a l cap k hk steps col (base x)

omit col
variable (caps K : ℕ → ℕ) (HK : ∀ n, need a n (caps n) ≤ K n)
  [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]
  (S : ∀ n, Steps a n (caps n) (K n)) (ok : ∀ n, Columns a n (caps n) (K n) (S n))

def blocks : Blocks p users caps (fun n => width a n (K n)) :=
  fun n => pieces a n (caps n) (K n) (HK n) (S n)

include ok in
theorem checked {X : Type} (base : X → Ietf.Primitives) (n : ℕ) :
    Checked a (blocks a caps K HK S) base n := by
  intro x v s aux body m
  exact registered a n (caps n) (K n) (HK n) (S n) (ok n)
    ⟨fun j => (v (j,0)).1,fun j => (v (j,0)).2.2.2,s,aux.2.2,body,m⟩
    (base x) (v (0,0)).2.2.1 aux rfl (v (0,0)).2.1

end
end Frodo.Security.SeedOnly.UniformGate.Stage
