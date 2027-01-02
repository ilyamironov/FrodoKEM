import RouteAction
import RouteLift

/-! A sparse row on the extended common register. The two query
    fragments and the marker run actual instruction lists. The seed
    exchange `feed` remains the typed reversible macro. The same prefix
    is reused across all rows. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 240000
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
local notation "C" => caps j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board₀" => Port p × Bank p U × P
attribute [local irreducible] placeWidth

local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "src" => SynthScan.seeds rs
local notation "E" => label a sz j z
local notation "reg" => AddressWire.Space p (width a sz j+1)
local notation "bankLabel" => fun (b : Bank p U) (x : P) => E (clear p,b,x)
local notation "flags₀" => SelectScan.flags a j z

attribute [local irreducible] AddressWire.Bridge.exchange pool

private def takeSeed (i : Fin M) (x : board₀) : board₀ :=
  (x.1,x.2.1,SynthScan.feed (fun s => src s i) x.2.2)

private theorem takeSeed_inv (i : Fin M) :
    Function.Involutive (takeSeed a j (caps:=caps) i) :=
  fun x => Prod.ext rfl (Prod.ext rfl (SynthScan.feed_inv (fun s => src s i) x.2.2))

/-- This is the existing seed transaction, still a macro, extended by
    the identity on the clean marker workspace. -/
def feed (i : Fin M) : Program p reg :=
  .block (.fixed (SelectScan.lift E (label_inj a sz j z)
    (takeSeed a j (caps:=caps) i) (takeSeed_inv a j (caps:=caps) i)))

variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (width a sz j))

theorem feed_along (i : Fin M) (b : Bank p U) :
    Along (bankLabel b)
      (SynthScan.invert (SynthScan.feed (fun s => src s i)) (SynthScan.feed_inv _))
      (Assembly.gate h T (feed a sz j z i)) := by
  intro s t eq x
  refine Eq.trans ?_ (eq (SynthScan.feed (fun s => src s i) x))
  exact SelectScan.lift_at E (label_inj a sz j z)
    (takeSeed a j (caps:=caps) i) (takeSeed_inv a j (caps:=caps) i) t (clear p,b,x)

/-- Query and marker specifications for a single mode. The identically
    addressed lists in both cases are given by `lift` and `code`. -/
structure RowOps : Prop where
  ask : ∀ b : Bank p U, Along (bankLabel b)
    ((SynthScan.ask p M (addressWidth p) Y).run T)
    (Assembly.gate h T (mode (lift a sz j (scanFragment a sz j z).code)))
  toggle : ∀ (i : Fin M) (x : board₀), Moves (Assembly.gate h T (mode (code a sz j z i)))
    (E x) (E (step a j z i x))

theorem rowOps_logical : RowOps a sz j z h T AddressWire.run where
  ask b := Free.chain (SelectScan.shared_row a sz j z h T _ (SelectScan.ideal_ports a sz j z h T) b)
    (lift_logical a sz j (scanFragment a sz j z).code h T)
  toggle i x := logical a sz j z i h T x

theorem rowOps_seeded {t : ℕ} (coin : Coins p t) :
    RowOps a sz j z (PrivateCoins.eval coin) T (AddressWire.seeded coin) where
  ask b := Free.chain (SelectScan.shared_row a sz j z (PrivateCoins.eval coin) T _
    (SelectScan.seeded_ports a sz j z T coin) b)
    (lift_seeded a sz j (scanFragment a sz j z).code coin T)
  toggle i x := by
    change Moves ((AddressWire.compile coin (code a sz j z i)).run T) _ _
    rw [elementary_seeded _ (elementary a sz j z i) coin T]
    exact logical a sz j z i (PrivateCoins.eval coin) T x

variable (ok : RowOps a sz j z h T mode)

include ok in
theorem toggle_along (i : Fin M) (b : Bank p U) :
    Along (bankLabel b)
      (SynthScan.invert (SynthScan.mark i (fun y => flags₀ b y i)) (SynthScan.mark_inv _ _))
      (Assembly.gate h T (mode (code a sz j z i))) := by
  intro s t eq x
  have mv := ok.toggle i (step a j z i (clear p,b,x)) t
  rw [step_inv a j z i (clear p,b,x)] at mv
  exact mv.trans (eq _)

def row (i : Fin M) : Program p reg :=
  let seed := feed a sz j z i
  let ask := mode (lift a sz j (scanFragment a sz j z).code)
  .seq seed (.seq ask (.seq (mode (code a sz j z i)) (.seq ask seed)))

include ok in
theorem row_along (i : Fin M) (b : Bank p U) :
    Along (bankLabel b)
      ((SynthScan.check (a:=addressWidth p) (fun s => src s i)
        (fun s => flags₀ b s i) i).run T)
      (Assembly.gate h T (row a sz j z mode i)) := by
  have f := feed_along a sz j z h T i b
  have m := toggle_along a sz j z h T mode ok i b
  have t := ok.ask b
  exact f.then_gate (t.then_gate (m.then_gate (t.then_gate f)))

def rows : List (Fin M) → Program p reg
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | i :: is => .seq (rows is) (row a sz j z mode i)

include ok in
theorem rows_along (is : List (Fin M)) (b : Bank p U) :
    Along (bankLabel b)
      ((SynthScan.gather (a:=addressWidth p) src (flags₀ b) is).run T)
      (Assembly.gate h T (rows a sz j z mode is)) := by
  induction is with
  | nil => exact fun _ _ eq => eq
  | cons i is ih => exact ih.then_gate (row_along a sz j z h T mode ok i b)

/-- One concrete row in the ideal and seeded interpretations. -/
theorem row_correct {t : ℕ} (coin : Coins p t) (i : Fin M) (b : Bank p U) :
    let spec := (SynthScan.check (a:=addressWidth p) (fun s => src s i)
      (fun s => flags₀ b s i) i).run T
    Along (bankLabel b) spec (Assembly.gate h T (row a sz j z AddressWire.run i)) ∧
    Along (bankLabel b) spec (Assembly.gate (PrivateCoins.eval coin) T
      (row a sz j z (AddressWire.seeded coin) i)) :=
  ⟨row_along a sz j z h T _ (rowOps_logical a sz j z h T) i b,
   row_along a sz j z _ T _ (rowOps_seeded a sz j z T coin) i b⟩

/-- The same physical addresses and scratch bank serve the full sparse
    traversal, including the two padding slots when q is zero. -/
theorem gather_correct {t : ℕ} (coin : Coins p t) (b : Bank p U) :
    let is := List.finRange M
    let spec := (SynthScan.gather (a:=addressWidth p) src (flags₀ b) is).run T
    Along (bankLabel b) spec (Assembly.gate h T (rows a sz j z AddressWire.run is)) ∧
    Along (bankLabel b) spec (Assembly.gate (PrivateCoins.eval coin) T
      (rows a sz j z (AddressWire.seeded coin) is)) :=
  ⟨rows_along a sz j z h T _ (rowOps_logical a sz j z h T) _ b,
   rows_along a sz j z _ T _ (rowOps_seeded a sz j z T coin) _ b⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
