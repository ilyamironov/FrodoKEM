import SpreadCorrect
import SpreadPrepare
import CollectScan
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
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
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "B" => addressWidth p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool
local notation "reg" => AddressWire.Space p (width a sz j+1)

local notation "src₀" => SynthScan.seeds rs
local notation "flags₀" => SelectScan.flags a j z
attribute [local irreducible] AddressWire.Bridge.exchange pool
variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "seed₀" => PrivateCoins.eval coin
local notation "V₀" => fun xs => Assembly.gate h T (AddressWire.run xs)
local notation "V₁" => fun xs => Shared.Circuit.run T (AddressWire.compile coin xs)

private theorem chain {n : ℕ} (xs ys zs : List (AddressWire.Instr p (n+1)))
    {x y y' w w' : AddressWire.Space p (n+1)}
    (load : Moves (V₀ (xs ++ ys)) x y ∧ Moves (V₀ (ys ++ xs)) y x ∧
      Moves (V₁ (xs ++ ys)) x y' ∧ Moves (V₁ (ys ++ xs)) y' x)
    (l : Moves (V₀ zs) y w) (u : Moves (V₀ zs) w y)
    (l' : Moves (V₁ zs) y' w') (u' : Moves (V₁ zs) w' y') :
    Moves (V₀ (xs ++ ys ++ zs)) x w ∧ Moves (V₀ (zs ++ ys ++ xs)) w x ∧
    Moves (V₁ (xs ++ ys ++ zs)) x w' ∧ Moves (V₁ (zs ++ ys ++ xs)) w' x := by
  obtain ⟨f,g,f',g'⟩ := load
  dsimp only
  rw [List.append_assoc zs,AddressWire.run_append (xs ++ ys),AddressWire.run_append zs,
    AddressWire.compile_append coin T (xs ++ ys),AddressWire.compile_append coin T zs]
  exact ⟨f.next l,u.next g,f'.next l',u'.next g'⟩

/-- Load the bank, gather the flags and write the first flagged address.
    Reverse in dependency order, restoring even nonzero old flags and answers. -/
theorem bridge (answer : Ans) (x : Y) (old : Bits M) :
    let initial := E (clear p,Free.blank p U,(SynthScan.idle p,old),answer,x)
    let new := fun b => QROM.wordXor old (SynthScan.hit src₀ (flags₀ b) T x)
    let result := fun b => E (step a j (caps:=caps) (clear p,b,(SynthScan.idle p,new b),answer,x))
    let logged := result (digest z h)
    let actual := result (digest z seed₀)
    Moves (V₀ (prepare a sz j z)) initial logged ∧ Moves (V₀ (unprepare a sz j z)) logged initial ∧
    Moves (V₁ (prepare a sz j z)) initial actual ∧ Moves (V₁ (unprepare a sz j z)) actual initial := by
  intro initial new result logged actual
  let mid := fun b => (clear p,b,(SynthScan.idle p,new b),answer,x)
  have load := Collect.scan_bridge a sz j z h T coin answer x old
  have l := logical a sz j z h T (mid (digest z h))
  have l' := seeded a sz j z T coin (mid (digest z seed₀))
  have u := (restore a sz j z h T coin (mid (digest z h))).1
  have u' := (restore a sz j z h T coin (mid (digest z seed₀))).2
  exact chain h T coin (Collect.pass a sz j z) (Feed.gather a sz j z) (code a sz j)
    load l u l' u'

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Spread
