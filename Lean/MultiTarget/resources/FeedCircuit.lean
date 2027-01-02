import FeedLayout
import FeedGates
import RouteCircuit
import RoutePackedSeed
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))
local notation "D" => placeWidth a sz j
local notation "N₀" => dataBits p U
local notation "K₀" => pool p U
local notation "packed₀" => SelectScan.packed a sz j z
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "B" => 8*p.seedSEBytes
local notation "E" => label a sz j z
local notation "A" => boardAt N₀ K₀ (w:=D)
attribute [local irreducible] placeWidth

/-! The address branch bit is stored relative to the initial expansion
address. The tag is therefore active low. Both temporaries come from
the existing scratch pool, before the translated board. -/

theorem room (p : Profile) (u : ℕ) : 2 ≤ pool p u := by unfold pool; omega

def tmp (r : Fin 2) : Fin (width a sz j + 1) :=
  workAt N₀ D (room p U) r

def branch := A (tag a sz j)
def occupied := A (wire a sz j i (.slot (.inl ())))
def hasSeed := A (wire a sz j i (.slot (.inr (.inr (.inl ())))))
def bitIn (k : Fin (8*p.seedSEBytes)) :=
  A (wire a sz j i (.slot (.inr (.inr (.inr (BitSparse.Packed.reverseBytes _ k))))))
def bitOut (k : Fin (8*p.seedSEBytes)) := A (dst a sz j k)

local notation "s₀" => branch a sz j
local notation "s₁" => occupied a sz j i
local notation "s₂" => hasSeed a sz j i
local notation "f" => tmp a sz j
local notation "read₀" => bitIn a sz j i
local notation "write₀" => bitOut a sz j

def code : List (AddressWire.Instr p (width a sz j + 1)) :=
  bundle p s₀ s₁ s₂ (f 0) (f 1) read₀ write₀

/-- The tag and all expansion targets lie below the slot storage. -/
private theorem before_slot (p : Profile) (w u q n r : ℕ) :
    scanStart p u n + keyBits p ≤ slotPos p w u q n r (.inl ()) := by
  simp only [scanStart,slotPos,detectorStart]
  rw [Nat.mul_comm p.secBytes 8]
  omega

private theorem flags_order (p : Profile) (w u q n r : ℕ) :
    slotPos p w u q n r (.inl ()) <
      slotPos p w u q n r (.inr (.inr (.inl ()))) := by
  have h : (Physical.rowIndex (addressWidth p) (8*p.seedSEBytes)
      (.inr (.inr (.inl ())))).val = 1+(addressWidth p + 0) := rfl
  have z : (Physical.rowIndex (addressWidth p) (8*p.seedSEBytes) (.inl ())).val = 0 := rfl
  simp only [slotPos,h,z]
  omega

private theorem data_order (p : Profile) (w u q n r : ℕ) (b : Fin (8*p.seedSEBytes)) :
    slotPos p w u q n r (.inr (.inr (.inl ()))) <
      slotPos p w u q n r (.inr (.inr (.inr b))) := by
  have h : (Physical.rowIndex (addressWidth p) (8*p.seedSEBytes)
      (.inr (.inr (.inl ())))).val = 1+(addressWidth p + 0) := rfl
  have v : (Physical.rowIndex (addressWidth p) (8*p.seedSEBytes)
      (.inr (.inr (.inr b)))).val = 1+(addressWidth p+(1+b.val)) := rfl
  simp only [slotPos,h,v]
  omega

omit hu hc in
theorem good : Good s₀ s₁ s₂ (f 0) (f 1) read₀ write₀ := by
  have low := before_slot p W U Q N i.val
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change N₀+0 < N₀+1
    omega
  · change N₀+1 < N₀+K₀+(scanStart p U N+0)
    have := room p U
    omega
  · change N₀+K₀+(scanStart p U N+0) < N₀+K₀+slotPos p W U Q N i.val (.inl ())
    unfold keyBits at low
    omega
  · exact Nat.add_lt_add_left (flags_order p W U Q N i.val) (N₀+K₀)
  · intro k
    change N₀+K₀+(scanStart p U N+0) < N₀+K₀+(scanStart p U N+(1+(8*p.seedSEBytes+k.val)))
    omega
  · intro k
    change N₀+K₀+(scanStart p U N+(1+(8*p.seedSEBytes+k.val))) <
      N₀+K₀+slotPos p W U Q N i.val (.inl ())
    unfold keyBits at low
    omega
  · intro k
    exact Nat.add_lt_add_left (data_order p W U Q N i.val (BitSparse.Packed.reverseBytes _ k)) (N₀+K₀)
  · intro k l h
    have e := congrArg Fin.val h
    simp only [bitOut,boardAt,dst,Fin.val_natAdd] at e
    exact Fin.ext (by omega)

omit hu hc in
theorem elementary : ∀ g ∈ code a sz j i, MarkGate.Elementary g :=
  bundle_elementary p (good a sz j i)

def gates (p : Profile) := 8*p.seedSEBytes + 6

omit hu hc in
theorem length : (code a sz j i).length = gates p := by
  simp only [code,bundle,List.length_append,List.length_cons,List.length_nil,List.length_map,
    List.length_finRange,gates]
  omega

omit hu hc in
theorem no_queries {t : ℕ} (c : Coins p t) :
    (AddressWire.run (code a sz j i)).calls = 0 ∧
    (AddressWire.compile c (code a sz j i)).queries = 0 :=
  elementary_queries _ (elementary a sz j i) c


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
