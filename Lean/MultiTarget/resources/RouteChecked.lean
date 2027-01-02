import RouteGenerated
import StructFixed

/-! Discharge all instruction checks for an arbitrary source family. The
gate lists depend on public data alone. No printer is used here. -/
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
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d : ℕ}
open QuantumChallengeCell RewindAmplify SparseDB Physical
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {u c k : ℕ}
variable {users work : ℕ → ℕ} (a : Source.Family p users work)
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

attribute [local irreducible] compile
theorem lowering (z : Packet p (users n) cap) (h : Tape p) (T : Table p) :
    let rs := splitTape p h
    let g := rs.1
    let v := z.1
    let t := Wire.emit g (Parallel.compile ((a.strategy n T).play v.keys)) (Hist.empty (limit:=cap))
    let aux : Shared.Coins p (users n) cap := (rs.2.1,rs.2.2,v.pads)
    Lowered (g ∘ v.keys) v.fallback (MatrixOracle.reencrypt z.2 v.keys g T)
      TwoMarks.pad t ((a.strategy n T).initial v.keys) v.salt aux v.body h T v.candidate
      (pieces a n cap z) (a.uniform.time n) (depth a n) := by
  let d := compile a n cap
  exact ⟨frame h T (work n) (a.uniform.time n) d.room (programs a n cap z h T).fits,d.correct z h T⟩

theorem registered (v : Wire.PublicData p (users n) cap) (base : Ietf.Primitives)
    (g : G₁ p) (aux : Shared.Coins p (users n) cap) (pad : v.pads = aux.2.2) (T : Table p) :
    let t := Wire.emit g (Parallel.compile ((a.strategy n T).play v.keys)) (Hist.empty (limit:=cap))
    let enc := fun x => (pke p (primitives p base T)).encrypt (v.keys (digestOwner p (g ∘ v.keys) x))
    Lowered (g ∘ v.keys) v.fallback enc TwoMarks.pad t ((a.strategy n T).initial v.keys)
      v.salt aux v.body ((splitTape p).symm (g,aux.1,aux.2.1)) T v.candidate
      (pieces a n cap (v,MatrixOracle.registered (ofBase p base) v.keys))
      (a.uniform.time n) (depth a n) := by
  have ok := lowering a n cap (v,MatrixOracle.registered (ofBase p base) v.keys)
    ((splitTape p).symm (g,aux.1,aux.2.1)) T
  rw [Equiv.apply_symm_apply] at ok
  dsimp only at ok
  rw [MatrixOracle.reencrypt_eq,pad] at ok
  exact ok

variable {caps : ℕ → ℕ}
section
variable [∀ i, NeZero (users i)] [∀ i, NeZero (caps i)]

def familyWidth (a : Source.Family p users work) (caps : ℕ → ℕ) [∀ i, NeZero (caps i)] :=
  fun i => wires a i (caps i)

def blocksFor (a : Source.Family p users work) (caps : ℕ → ℕ) [∀ i, NeZero (caps i)] :
    Blocks p users caps (familyWidth a caps) :=
  fun i => pieces a i (caps i)

theorem checked {X : Type} (base : X → Ietf.Primitives) (i : ℕ) :
    Checked a (blocksFor a caps) base i := by
  intro x v s aux body m
  exact registered a i (caps i) ⟨fun j => (v (j,0)).1,fun j => (v (j,0)).2.2.2,s,aux.2.2,body,m⟩
    (base x) (v (0,0)).2.2.1 aux rfl (v (0,0)).2.1
end

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
