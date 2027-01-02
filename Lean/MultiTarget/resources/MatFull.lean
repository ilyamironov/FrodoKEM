import MatJoin
import MatSplit
import MatAdaptive
import MatSchedule

/-! Whole measured sources on the two-level gate model. The rotation
parameters are exact complex numbers. No description-size or uniformity
bound on these parameters is part of this result. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open Source PrivateCoins Assembly RewindAmplify QuantumChallengeCell
open Wire

abbrev slots (p : Profile) := Fintype.card (Fetch.Location p)
def index (p : Profile) : Fin (slots p) ≃ Fetch.Location p :=
  (Fintype.equivFin _).symm

abbrev board (p : Profile) (w q : ℕ) :=
  Circuit.dim (slots p) (width p w q)

def pairTarget (p : Profile) (w q : ℕ) : Target p w q (Register p (board p w q)) where
  make V := Circuit.split_script (Circuit.listing (w:=width p w q) (index p) V)
  correct h T m l P V ts fin ok :=
    ⟨_, Circuit.split_parts _ (Circuit.listing_ok (w:=width p w q) (index p)
      h T l m P V ts fin ok)⟩

variable {users work : ℕ → ℕ} [LinearOrder (Derive p)]
  (f : Source.Family p users work) (n : ℕ) [NeZero (users n)]
  (cap : ℕ) [NeZero cap]

def program (z : Packet p (users n) cap) :=
  Circuit.expand (Circuit.listing (w:=width p (work n) (f.uniform.time n)) (index p)
    (controllers f n cap z.1 z.2))

def full (A : Oracle p) (z : Wire.PublicData p (users n) cap) :=
  (program f n cap (z, ((Port.fill A z.keys).perm (Port.blank p, empty p (users n))).2)).script

theorem full_registered (A : Oracle p) (z : Wire.PublicData p (users n) cap) :
    full f n cap A z = (program f n cap (z,registered A z.keys)).script := by
  rw [full,Port.fill_clean]

theorem full_refines (base : Ietf.Primitives) :
    Refines (full f n cap (ofBase p base)) base (f.strategy n)
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) :=
  generate_refines f n cap (pairTarget p (work n) (f.uniform.time n)) base

theorem full_implements (base : Ietf.Primitives) :
    Shared.Implements (fullMachine (Assembly.emit (full f n cap (ofBase p base)) (probes f n)))
      base (f.strategy n) (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) :=
  Assembly.assembled _ _ _ _ _ _ _ (full_refines f n cap base).parts

theorem full_readout (base : Ietf.Primitives)
    (v : GHS5.Slot (users n) cap → Rich p)
    (s : GHS5.Slot (users n) cap → Salt p) (aux : Shared.Coins p (users n) cap)
    (body : GHS5.Slot (users n) cap → Body p) (m : GHS5.Slot (users n) cap → Field p) :
    measureScript ((splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)) (v (0,0)).2.1
      (full f n cap (ofBase p base)
        ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩) =
    UniformGate.decision base (f.strategy n) cap v s aux body :=
  (full_refines f n cap base).forward_eq v s aux body m

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
