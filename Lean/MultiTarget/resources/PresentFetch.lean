import PresentCorrect
import RouteLift

/-! Place the direct oracle on the same padded register as present. The
    two halves allow an intervening update of the bank, since either half
    works for every bank and hardware state. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
variable (i : Fin (users j))
local notation "D" => placeWidth a sz j
local notation "packed₀" => SelectScan.packed a sz j z
local notation "E" => label a sz j z
attribute [local irreducible] placeWidth

local notation "direct₀" => AddressWire.Fragment.code (directFragment a sz j z)
local notation "ask₀" => Route.lift a sz j direct₀
local notation "key₀" => (Sum.inl (Wire.PublicData.keys (Prod.fst z) i) : Figure5QuantumCPA.Addr p)
local notation "entry" => SelectScan.present a j z i

def enter := code a sz j z i ++ ask₀
def leave := ask₀ ++ code a sz j z i

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)

local notation "seed₀" => PrivateCoins.eval coin

private theorem present_clear (b : Bank p U) (x : P) : entry (clear p,b,x) = ((key₀,Prod.snd (clear p)),b,x) := by
  simp only [SelectScan.present,Equiv.swap_apply_left]

private theorem direct_moves (b : Bank p U) (x : P) (mode : AddressWire.Mode p D)
    (hp : SelectScan.Ports a sz j z h T mode) :
    Moves (Assembly.gate h T (mode direct₀)) (packed₀ ((key₀,Prod.snd (clear p)),b,x)) (packed₀ ((key₀,digest z h i),b,x)) ∧
    Moves (Assembly.gate h T (mode direct₀)) (packed₀ ((key₀,digest z h i),b,x)) (packed₀ ((key₀,Prod.snd (clear p)),b,x)) := by
  have row (v : Bits (p.secBytes*8)) (ψ : State (AddressWire.Space p (D+1))) :
      Assembly.gate h T (mode direct₀) ψ (packed₀ ((key₀,v),b,x)) =
        ψ (packed₀ ((key₀,QROM.wordXor v (digest z h i)),b,x)) :=
    SelectScan.private_row a sz j z h T mode hp key₀ v b x ψ
  have cancel : QROM.wordXor (digest z h i) (digest z h i) = (clear p).2 :=
    funext (fun _ => Bool.xor_self _)
  have get : QROM.wordXor (clear p).2 (digest z h i) = digest z h i :=
    funext (fun _ => Bool.false_xor _)
  constructor
  · intro ψ
    rw [row,cancel]
  · intro ψ
    rw [row,get]

local notation "first₀" => enter a sz j z i
local notation "last₀" => leave a sz j z i

/-- Present the public key and obtain its digest. -/
theorem enter_correct (b : Bank p U) (x : P) :
    Moves (Assembly.gate h T (AddressWire.run first₀)) (E (clear p,b,x)) (E ((key₀,digest z h i),b,x)) ∧
    Moves ((AddressWire.compile coin first₀).run T) (E (clear p,b,x)) (E ((key₀,digest z seed₀ i),b,x)) := by
  have log := logical a sz j z i h T (clear p,b,x)
  have phy := seeded a sz j z i T coin (clear p,b,x)
  rw [present_clear a j z i b x] at log phy
  have ml := direct_moves a sz j z i h T b x _ (SelectScan.ideal_ports a sz j z h T)
  have mp := direct_moves a sz j z i seed₀ T b x _ (SelectScan.seeded_ports a sz j z T coin)
  rw [enter,AddressWire.run_append,AddressWire.compile_append]
  exact ⟨log.next (ml.1.along (Route.lift_logical a sz j direct₀ h T)),
    phy.next (mp.1.along (Route.lift_seeded a sz j direct₀ coin T))⟩

/-- Uncompute the digest before taking the key off the private port. -/
theorem leave_correct (b : Bank p U) (x : P) :
    Moves (Assembly.gate h T (AddressWire.run last₀)) (E ((key₀,digest z h i),b,x)) (E (clear p,b,x)) ∧
    Moves ((AddressWire.compile coin last₀).run T) (E ((key₀,digest z seed₀ i),b,x)) (E (clear p,b,x)) := by
  have back := restore a sz j z i h T coin (clear p,b,x)
  rw [present_clear a j z i b x] at back
  have ml := direct_moves a sz j z i h T b x _ (SelectScan.ideal_ports a sz j z h T)
  have mp := direct_moves a sz j z i seed₀ T b x _ (SelectScan.seeded_ports a sz j z T coin)
  rw [leave,AddressWire.run_append,AddressWire.compile_append]
  exact ⟨(ml.2.along (Route.lift_logical a sz j direct₀ h T)).next back.1,
    (mp.2.along (Route.lift_seeded a sz j direct₀ coin T)).next back.2⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Present
