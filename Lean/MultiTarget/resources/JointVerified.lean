import JointBudget
import ReserveShared
import ReserveRefines
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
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
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Free.Aux p U × Port p × P
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "aligned" => BitRecord.Select.aligned p
local notation "alg" => Free.prefixGate cx W Q k₀ ℓ (d:=2*Q) le_rfl z aligned le_rfl
local notation "emb" => fun x => Route.pad a sz j (Wired.embed a sz j z (initial p N,x))
local notation "d₀" => Route.width a sz j
local notation "reg" => AddressWire.Space p (d₀+1)
local notation "flat" => Flat.code a sz j z
attribute [local irreducible] placeWidth Route.pool

local notation "engine₀" => printer a sz
local notation "M" => 2*(Q+Q)+2
local notation "V" => (1+8*Q)*(4*Q)

/-- Fix the local layers from the public program. Decode the printed
selection circuit and the suffix control bits, using those same layers for
logical and coefficient execution. The default branch is unreachable. -/
def decoded (mode : AddressWire.Mode p d₀) : Program p reg :=
  match parse p d₀ (slots a sz j z) ((engine₀).machine.run j (serial true z) ((engine₀).time j)).output with
  | none => mode []
  | some (xs,ys) => Item.combine mode xs ys

theorem parsed (mode : AddressWire.Mode p d₀) :
    decoded a sz j z mode = middle a sz j z mode := by
  have e : parse p d₀ (slots a sz j z) ((engine₀).machine.run j (serial true z) ((engine₀).time j)).output = some (flat,Item.weave (slots a sz j z) tags) :=
    (printed a sz j z _ (ordered a sz j z)).2.2.1
  rw [decoded,e]
  rfl

variable (h : Tape p) (T : Table p) {t : ℕ} (coin : Coins p t)
local notation "ht" => PrivateCoins.eval coin
local notation "ideal₀" => decoded a sz j z AddressWire.run
local notation "seed₀" => decoded a sz j z (AddressWire.seeded coin)

theorem checked :
    let sim := (engine₀).machine.run j (serial true z) ((engine₀).time j)
    sim.state = none ∧ (slots a sz j z).length = 25 ∧
    parse p d₀ (slots a sz j z) sim.output = some (flat,Item.weave (slots a sz j z) tags) ∧
    Body a sz j z h T (gate h T ideal₀) ∧ Body a sz j z ht T (gate ht T seed₀) ∧
    (ideal₀).calls = 4*U+20 ∧ (seed₀).weighted 0 1 0 = 4*M+4 ∧ (seed₀).calls = 0 := by
  obtain ⟨done,_,input,_⟩ := printed a sz j z _ (ordered a sz j z)
  refine ⟨done,count a sz j z,input,?_⟩
  rw [parsed,parsed]
  exact ⟨all_ideal a sz j z h T,all_seeded a sz j z T coin,calls a sz j z coin⟩

/-- Correspondence of the full padded monitor using the parsed mixed
body. This is a theorem in the original monitor semantics. -/
theorem corresponds {Y : Type} (base : Y → Ietf.Primitives) :
    MatrixOracle.Monitor.Corresponds a base j
      (Reserve.build a sz j (fun pkt => decoded a sz j pkt AddressWire.run)) := by
  apply Reserve.corresponds
  intro pkt tape table
  dsimp only
  rw [parsed]
  exact all_ideal a sz j pkt tape table

open Physical QuantumDecapInstrument.Sequence
local notation "R" => Routed.Joint.programs a j (caps j) z ht T
local notation "v₀" => Branch.put (Stage.blank p)
  (emptyInit (EuclideanSpace.single (Source.blank p W false) 1) : State (Cells p W))

theorem seeded_basis (base : Ietf.Primitives) :
    BasisParts (Reserve.layout a sz j z ht T) ht T z.1.candidate
      (Control.compile (R).tree (Coherent.source_fits a j (caps j) z ht T base)
        v₀ (Coherent.Synth.norm_input p W) (Physical.emptyEntry p W)).plan
      (Reserve.schedule a sz j z (AddressWire.seeded coin) seed₀) := by
  rw [parsed]
  exact Reserve.seeded_basis a sz j z T _ coin base (all_seeded a sz j z T coin)

theorem pass_queries (n : ℕ) :
    let s := Reserve.schedule a sz j z AddressWire.run ideal₀
    (s.compile n).program.calls = V*(4*U+20) + (8*Q+2)*(2*U+1) ∧
    ((s.compile n).program.lower h).queries = V*(4*M+4) := by
  dsimp only
  rw [parsed,Reserve.calls,Reserve.queries]
  let c := Free.Finish.empty p
  obtain ⟨priv,_⟩ := calls a sz j z c
  rw [priv]
  refine ⟨rfl,congrArg (V * ·) ?_⟩
  rw [Shared.Circuit.queries,Program.weighted_lower,middle,Item.combine,Program.weighted,
    Item.weigh_logical,← AddressWire.queries c]
  rw [(Flat.queries a sz j z c).2]


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Join
