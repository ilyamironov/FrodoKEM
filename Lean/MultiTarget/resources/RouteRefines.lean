import RouteChecked

/-! Pointwise unconditional finite-alphabet compiler. All primitive costs
are those of the original parser. The uniformity question is separate. -/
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


def stream (z : Packet p (users n) cap) : List (Token p) :=
  Routed.emit (pieces a n cap z) (depth a n) (probes a n)

def parsed (A : MatrixOracle.Oracle p) (v : Wire.PublicData p (users n) cap) :=
  parse (wires a n cap) (stream a n cap (v, MatrixOracle.registered A v.keys))

attribute [local irreducible] pieces wires
theorem refines (base : Ietf.Primitives) :
    Refines (parsed a n cap (ofBase p base)) base (a.strategy n)
      (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (a.fit n) := by
  intro v s aux body m
  let z : Wire.PublicData p (users n) cap :=
    ⟨fun j => (v (j,0)).1,fun j => (v (j,0)).2.2.2,s,aux.2.2,body,m⟩
  have checks := registered a n cap z base (v (0,0)).2.2.1 aux rfl (v (0,0)).2.1
  dsimp only at checks ⊢
  exact columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Source.Adaptive.timed_generated a n cap _ _ _) checks

theorem monitor {X : Type} (base : X → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base n (parsed a n cap) :=
  fun x => refines a n cap (base x)

theorem forward (base : Ietf.Primitives) (v : GHS5.Slot (users n) cap → Rich p)
    (s : GHS5.Slot (users n) cap → Salt p) (aux : Shared.Coins p (users n) cap)
    (body : GHS5.Slot (users n) cap → Body p) (m : GHS5.Slot (users n) cap → Field p) :
    measureScript ((splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)) (v (0,0)).2.1
      (parsed a n cap (ofBase p base)
        ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩) =
    UniformGate.decision base (a.strategy n) cap v s aux body :=
  (refines a n cap base).forward_eq v s aux body m

theorem implements (base : Ietf.Primitives) :
    Shared.Implements (fullMachine (Assembly.emit (parsed a n cap (ofBase p base)) (probes a n)))
      base (a.strategy n) (a.uniform.time n) (a.uniform.time n) (a.uniform.time n) (a.fit n) :=
  Assembly.assembled _ _ _ _ _ _ _ (refines a n cap base).parts

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
