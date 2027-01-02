import LowLive
import SelectReversal
import ReserveMap

/-! Recover the selection guarantees on the original address register by
restricting each lifted action to the image of the zero-padding map. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Original
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open Source.Adaptive.Readout
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange Route.pool

section
variable {I K : Type} [Fintype I] [Fintype K] {f : I → K}
    {U : Unitary I} {V : Unitary K}

private theorem restrict_moves (inj : Function.Injective f) (along : Along f U V)
    {x y : I} (m : Moves V (f x) (f y)) : Moves U x y := by
  intro ψ
  let φ : State K := WithLp.toLp 2 (Function.extend f (fun i => ψ i) (fun _ => 0))
  have agree (i : I) : φ (f i) = ψ i := inj.extend_apply (fun k => ψ k) (fun _ => 0) i
  exact (along ψ φ agree y).symm.trans ((m φ).trans (agree x))

private theorem restrict_fixed (inj : Function.Injective f) (along : Along f U V)
    {x : I} (eq : V (Loader.vector (f x)) = Loader.vector (f x)) :
    U (Loader.vector x) = Loader.vector x := by
  have agree (i : I) : Loader.vector (f x) (f i) = Loader.vector x i := by
    simp [Loader.vector, inj.eq_iff]
  ext i
  rw [← along _ _ agree, eq, agree]

end

open QuantumChallengeCell QuantumSparseStorage QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Control.Structural Physical
variable {p : Profile}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
    (h : Tape p) (T : Table p)
    {U : Unitary (AddressWire.Space p (placeWidth a sz j+1))}
    {V : Unitary (AddressWire.Space p (Route.width a sz j+1))}

theorem clean_of_along (along : Along (Route.pad a sz j) U V)
    (ok : Route.Flat.CleanPair a sz j z h T V) : SelectScan.CleanPair a sz j z h T U := by
  intro v x hx user ct idx hit enc
  have inj := Route.Reserve.pad_inj a sz j
  have pair := ok v x hx user ct idx hit enc
  exact ⟨restrict_moves inj along pair.1, restrict_moves inj along pair.2⟩

theorem correct_of_along (along : Along (Route.pad a sz j) U V)
    (ok : Route.Flat.Correct a sz j z h T V) : SelectScan.Correct a sz j z h T U := by
  have inj := Route.Reserve.pad_inj a sz j
  constructor
  · intro A ha i hi x hx user ct idx hit
    let prog := Routed.Joint.programs a j (caps j) z h T
    let tick₀ := Control.Structural.tick (Routed.Joint.Run.tree prog) (Routed.Joint.Run.height prog) A i
    let v := tick₀.eval (Physical.emptyEntry p (widths j)) (EuclideanSpace.single x 1)
    have step := Route.Reserve.along_iff inj along (Machine.loaded a sz j z h T A i x)
      (Machine.loaded a sz j z h T A i) v
    exact step.mp (ok.1 A ha i hi x hx user ct idx hit)
  · intro A ha i hi x hx off
    exact restrict_fixed inj along (ok.2 A ha i hi x hx off)

theorem ideal_correct :
    SelectScan.Correct a sz j z h T (Assembly.gate h T (AddressWire.run (selection a sz j z))) :=
  correct_of_along a sz j z h T (Route.lift_logical a sz j (selection a sz j z) h T)
    (Low.ideal_correct a sz j z h T)

theorem clean_ideal :
    SelectScan.CleanPair a sz j z h T (Assembly.gate h T (AddressWire.run (selection a sz j z))) :=
  clean_of_along a sz j z h T (Route.lift_logical a sz j (selection a sz j z) h T)
    (Low.clean_ideal a sz j z h T)

variable {t : ℕ} (coin : Coins p t)

theorem seeded_correct :
    SelectScan.Correct a sz j z (PrivateCoins.eval coin) T
      ((AddressWire.compile coin (selection a sz j z)).run T) :=
  correct_of_along a sz j z _ T (Route.lift_seeded a sz j (selection a sz j z) coin T)
    (Low.seeded_correct a sz j z T coin)

theorem clean_seeded :
    SelectScan.CleanPair a sz j z (PrivateCoins.eval coin) T
      ((AddressWire.compile coin (selection a sz j z)).run T) :=
  clean_of_along a sz j z _ T (Route.lift_seeded a sz j (selection a sz j z) coin T)
    (Low.clean_seeded a sz j z T coin)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Original
