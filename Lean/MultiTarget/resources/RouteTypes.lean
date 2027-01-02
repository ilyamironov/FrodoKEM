import MarkVerified
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-- Physical inputs read from the unchanged portion of a packed board. -/
inductive Tap (p : Profile) (u : ℕ)
  | bank (user : Fin u) (b : Fin (p.secBytes*8))
  | reply (b : Fin (rowBits p))
  | op (b : Fin 20)
  | user (j : Fin u)
  | latch (b : Source.Position p)
  | slot (b : SlotGates.Slot (addressWidth p) (8*p.seedSEBytes))

inductive Literal (p : Profile)
  | key (i : Fin p.n) (j : Fin 8) (k : Fin p.d)
  | matrix (i j : Fin p.n) (k : Fin p.d)
  | fallback (b : Source.Position p)

def literal {p : Profile} {u c : ℕ} [NeZero u] [NeZero c]
    (z : Packet p u c) (v : Fin u) : Literal p → Bool
  | .key i j k => (BitVec.ofFin ((z.1.keys v).B i j)).getLsbD k.val
  | .matrix i j k => (BitVec.ofFin (z.2 v i j)).getLsbD k.val
  | .fallback b => Source.fill (p:=p) (z.1.body (0,0),z.1.salt (0,0)) b

inductive Feed (p : Profile)
  | hot
  | active
  | bank (b : Fin (p.secBytes*8))
  | reply (b : Fin (rowBits p))
  | latch (b : Source.Position p)
  | slot (b : SlotGates.Slot (addressWidth p) (8*p.seedSEBytes))
  | pub (l : Literal p)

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
local notation "S₀" => BitSparse.Packed.reserveSize p W Q k₀

def values (x : board) : Tap p U → Bool
  | .bank v b => x.2.1 v b
  | .reply b => x.2.2.1.1.2 b
  | .op b => x.2.2.2.2.1 (.inl b)
  | .user v => (Pulse.Payload.readParts (p:=p) (w:=W) (u:=U) (4*Q) x.2.2.2.2.1).user v
  | .latch b => (Pulse.Payload.readParts (p:=p) (w:=W) (u:=U) (4*Q) x.2.2.2.2.1).latch b
  | .slot b =>
    let n := BitSparse.width p W Q S₀ + 1
    let work : Bits n := fun t => x.2.2.2.2.2.2.2.2 (Wide.pin p n t)
    SynthScan.table p W (addressWidth p) (2*(Q+Q)) (2*Q) S₀ work (i,b)

local notation "vals" => values a j (caps:=caps) i
local notation "parts₀" => Pulse.Payload.readParts (p:=p) (w:=W) (u:=U) (4*Q)

def fields (x : board) (v : Fin U) : Feed p → Bool
  | .hot => (rowInputs a j z x.2.1 x.2.2.2.2 i x.2.2.1.1.2 v).hot
  | .active => decide ((parts₀ x.2.2.2.2.1).op.val = 15)
  | .bank b => vals x (.bank v b)
  | .reply b => vals x (.reply b)
  | .latch b => vals x (.latch b)
  | .slot b => vals x (.slot b)
  | .pub l => literal z v l

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
