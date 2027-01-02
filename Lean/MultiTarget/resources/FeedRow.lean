import RouteRow
import FeedCircuit

namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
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
set_option maxHeartbeats 540000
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

/-- Every action in a row is now a flat gate list. The two query lists
and the two feed lists are identical, with one marker between them. -/
def row (i : Fin M) : List (AddressWire.Instr p (width a sz j+1)) :=
  let seed := code a sz j i
  let ask := Route.lift a sz j (scanFragment a sz j z).code
  seed ++ (ask ++ (Route.code a sz j z i ++ (ask ++ seed)))

/-- The recursive specification executes the tail before the head. -/
def rows (is : List (Fin M)) := is.reverse.flatMap (row a sz j z)

def gather := rows a sz j z (List.finRange M)

theorem rows_cons (i : Fin M) (is : List (Fin M)) :
    rows a sz j z (i::is) = rows a sz j z is ++ row a sz j z i := by
  simp only [rows,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (width a sz j))
local notation "V" => fun xs => Assembly.gate h T (mode xs)

/-- Concatenation in the selected interpretation and the three physical
operations required by the sparse scan. -/
structure ScanOps : Prop extends Route.RowOps a sz j z h T mode where
  seed : ∀ (i : Fin M) (x : board₀), Moves (V (code a sz j i))
    (E x) (E (step a j (caps:=caps) i x))
  append : ∀ xs ys, V (xs ++ ys) = (V xs).trans (V ys)
  empty : V [] = LinearIsometryEquiv.refl ℂ _

variable (ok : ScanOps a sz j z h T mode)

include ok in
theorem seed_along (i : Fin M) (b : Bank p U) :
    Along (bankLabel b)
      (SynthScan.invert (SynthScan.feed (fun s => src s i)) (SynthScan.feed_inv _))
      (V (code a sz j i)) := by
  intro s t eq x
  have mv := ok.seed i (step a j (caps:=caps) i (clear p,b,x)) t
  rw [step_inv a j (caps:=caps) i (clear p,b,x)] at mv
  exact mv.trans (eq _)

include ok in
theorem row_along (i : Fin M) (b : Bank p U) :
    Along (bankLabel b)
      ((SynthScan.check (a:=addressWidth p) (fun s => src s i)
        (fun s => flags₀ b s i) i).run T)
      (V (row a sz j z i)) := by
  have f := seed_along a sz j z h T mode ok i b
  have m := Route.toggle_along a sz j z h T mode ok.toRowOps i b
  have t := ok.ask b
  simp only [row,ok.append]
  exact f.then_gate (t.then_gate (m.then_gate (t.then_gate f)))

include ok in
theorem rows_along (is : List (Fin M)) (b : Bank p U) :
    Along (bankLabel b)
      ((SynthScan.gather (a:=addressWidth p) src (flags₀ b) is).run T)
      (V (rows a sz j z is)) := by
  induction is with
  | nil =>
    change Along _ _ (V [])
    rw [ok.empty]
    exact fun _ _ eq => eq
  | cons i is ih =>
    rw [rows_cons,ok.append]
    exact ih.then_gate (row_along a sz j z h T mode ok i b)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Feed
