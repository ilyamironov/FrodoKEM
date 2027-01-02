import SynthMachine
import SynthQuery
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize)
variable (cx : Address (Derive p) (addressWidth p)) (ok : BitRecord.Select.Aligned cx)
variable {users widths : ℕ → ℕ}
    (a : Source.Family p users widths) (j : ℕ)
    [NeZero (users j)] (cap : ℕ) [NeZero cap] (z : Packet p (users j) cap)
    {t : ℕ} (coin : Coins p t) (T : Table p) (k : ℕ)
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "h₀" => PrivateCoins.eval coin
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "R" => Routed.Joint.programs a j cap z h₀ T
local notation "Z" => Physical.emptyEntry p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "F₀" => Pins.Code p W U Q
-- Keep the instruction alphabet's function space identical to the one
-- in the generic reversible multiplexer, including its finite enumeration.
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _

variable (hk : SynthField.need p (widths j) ≤ k)
local notation "J" => Coherent.Space p W Q k ℓ
local notation "P" => Hardware p W U Q k ℓ
local notation "C" => SynthScan.Scratch p (2*(Q+Q)+2)
local notation "D" => Val (addressWidth p) → Bool
local notation "emb" => place (p:=p) (u:=U) W Q k ℓ
local notation "mp" => place_inj (p:=p) (u:=U) W Q k ℓ

open WidePort.Sparse.Turn (sizeBound)
open Wide.Common.Direct (limit)
open Figure5LimitedEncoding (bits)
variable {X : Type} [Fintype X]

theorem series_count (f : ℕ → Shared.Circuit p X) (r n : ℕ)
    (h : ∀ i, (f i).queries = n) : (series f r).queries = r*n := by
  induction r generalizing f with
  | zero => exact (Nat.zero_mul _).symm
  | succ r ih =>
    change (f 0).queries + (series (fun i => f (i+1)) r).queries = _
    rw [h,ih _ (fun i => h _),Nat.succ_mul,Nat.add_comm]

theorem series_bound (f : ℕ → Shared.Circuit p X) (r n : ℕ)
    (h : ∀ i, (f i).locals ≤ n) : (series f r).locals ≤ r*n+1 := by
  induction r generalizing f with
  | zero => simp [series,Shared.Circuit.locals,Shared.Circuit.charge]
  | succ r ih =>
    change (f 0).locals + (series (fun i => f (i+1)) r).locals ≤ _
    exact (Nat.add_le_add (h 0) (ih _ (fun i => h _))).trans_eq (by ring)

local notation "blk" => blockFor cx ok a j cap z coin k ℓ hk

theorem block_queries (A : Pass) :
    (blk A).queries = 4*Q*(16*Q+10) :=
  series_count _ _ _ (fun _ => circuit_queries ..)

def total (q : ℕ) := (1+8*q)*(4*q*(16*q+10))

/-- Calls are counted on the emitted oracle program with its reflected
probe list, including the startup and final decision. -/
theorem machine_queries :
    (machine cx ok a j cap z coin k hk).code.queries = total Q := by
  let s := script cx ok a j cap z coin k hk
  let load := 4*Q*(16*Q+10)
  have boot_eq : s.boot.weighted 0 1 0 = load := by
    change 0 + (blk .boot).queries = load
    rw [block_queries,Nat.zero_add]
  have dec_eq : s.decide.weighted 0 1 0 = 0 := rfl
  let f := cells cx ok a j cap z coin k hk
  have cell_eq (i) : Assembly.Cell.cost 0 1 0 (f i) = load+load := by
    change (blk (.pre i.val)).queries + 2*0 + (blk (.post i.val)).queries = _
    rw [block_queries,block_queries,Nat.add_zero]
  have sum_eq : (s.cells.map (Assembly.Cell.cost 0 1 0)).sum = (Q+Q)*(load+load) := by
    change ((List.ofFn f).map _).sum = _
    rw [List.map_ofFn]
    simp [Function.comp_def,cell_eq,List.ofFn_const]
  change (((s.compile (Q+Q)).program.lower (fun _ => Stage.blank p)).charge 1 0) = total Q
  rw [Program.weighted_lower,Assembly.Script.compile_cost,boot_eq,sum_eq,dec_eq]
  unfold load total
  ring

theorem amplified_queries (r : ℕ) :
    ((machine cx ok a j cap z coin k hk).execute r).queries = (2*r+1)*total Q := by
  rw [Shared.Monitor.execute,Shared.Circuit.amplify_queries,machine_queries]

theorem total_poly {q r : ℕ → ℕ} (hq : Poly q) (hr : Poly r) :
    Poly fun i => (2*r i+1)*total (q i) := by
  have one := Poly.const 1
  exact (((Poly.const 2).mul hr).add one).mul ((one.add ((Poly.const 8).mul hq)).mul
    (((Poly.const 4).mul hq).mul (((Poly.const 16).mul hq).add (Poly.const 10))))

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
