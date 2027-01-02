import SynthCalls
import SynthSize
import SynthLocal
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

open Figure5LimitedEncoding (bits)

def passSize (p : Profile) (w q : ℕ) := 4*q*blocks p w q+1
def nodes (p : Profile) (w q : ℕ) :=
  let b := passSize p w q
  1+b+2*((q+q)*(b+2+b)+1)+(2*(q+q)+4)

local notation "blk" => blockFor cx ok a j cap z coin k ℓ hk
local notation "b₁" => passSize p W Q

theorem bound (A : Pass) : (blk A).locals ≤ b₁ :=
  series_bound _ _ _ (fun _ => circuit_count ..)

theorem machine_nodes :
    (machine cx ok a j cap z coin k hk).code.locals ≤ nodes p W Q := by
  let s := script cx ok a j cap z coin k hk
  have boot_le : s.boot.weighted 1 0 1 ≤ 1+b₁ :=
    Nat.add_le_add_left (bound cx ok a j cap z coin k hk .boot) _
  have dec_eq : s.decide.weighted 1 0 1 = 1 := rfl
  have len : s.cells.length = Q+Q := List.length_ofFn
  have cell_le : ∀ i ∈ s.cells, Assembly.Cell.cost 1 0 1 i ≤ b₁+2+b₁ := by
    intro i hi
    change i ∈ List.ofFn _ at hi
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hi
    exact Nat.add_le_add (Nat.add_le_add_right (bound cx ok a _ cap z coin k hk (.pre r.val)) 2)
      (bound cx ok a _ cap z coin k hk (.post r.val))
  have sum_le : (s.cells.map (Assembly.Cell.cost 1 0 1)).sum ≤ (Q+Q)*(b₁+2+b₁) := by
    have h : ∀ xs : List (Assembly.Cell p P),
        (∀ i ∈ xs, Assembly.Cell.cost 1 0 1 i ≤ b₁+2+b₁) →
        (xs.map (Assembly.Cell.cost 1 0 1)).sum ≤ xs.length*(b₁+2+b₁) := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        intro good
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length (b₁+2+b₁),
          Nat.add_comm (xs.length * (b₁+2+b₁)) (b₁+2+b₁)]
        exact Nat.add_le_add (good i List.mem_cons_self)
          (ih fun p h => good p (List.mem_cons_of_mem i h))
    exact (h _ cell_le).trans_eq (congrArg (fun n => n*(b₁+2+b₁)) len)
  change (((s.compile (Q+Q)).program.lower (fun _ => Stage.blank p)).charge 0 1) ≤ _
  rw [Program.weighted_lower,Assembly.Script.compile_cost,dec_eq,len,Nat.mul_one]
  exact Nat.add_le_add_right (Nat.add_le_add boot_le (Nat.mul_le_mul_left 2 (Nat.add_le_add_right sum_le 1))) _

def tariff (p : Profile) (w q r x y : ℕ) :=
  (2*r+1)*(total q*x+nodes p w q*y)+2*r*y

theorem resources (r x y : ℕ) :
    let m := machine cx ok a j cap z coin k hk
    (m.execute r).queries = (2*r+1)*total Q ∧
    (m.execute r).charge x y ≤ tariff p W Q r x y ∧
    Storage.bits (Assembly.Joint (Q+Q) P) ≤ allocation p W U cap Q k t := by
  refine ⟨amplified_queries cx ok a j cap z coin k hk r,?_,width ..⟩
  rw [Shared.Monitor.execute,Shared.Circuit.amplify_cost,Shared.Circuit.price,machine_queries]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right y (machine_nodes cx ok a j cap z coin k hk)) _)) _

theorem tariff_poly {Ps : ℕ → Profile} {Ws Qs Rs Xs Ys : ℕ → ℕ}
    (hw : Poly Ws) (hq : Poly Qs) (hr : Poly Rs) (hx : Poly Xs) (hy : Poly Ys)
    (hs : Poly fun i => 8*(Ps i).seedSEBytes) (hf : Poly fun i => 8*(Ps i).secBytes)
    (hz : Poly fun i => 8*(Ps i).saltBytes) (hb : Poly fun i => rowBits (Ps i))
    (ha : Poly fun i => bits (Ps i)) :
    Poly fun i => tariff (Ps i) (Ws i) (Qs i) (Rs i) (Xs i) (Ys i) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have four := Poly.const 4
  have per := ((four.mul hq).mul (count_poly hs hf hz hb ha hw hq)).add one
  have times := hq.add hq
  have loc := ((one.add per).add (two.mul ((times.mul ((per.add two).add per)).add one))).add
    ((two.mul times).add four)
  have calls := (one.add ((Poly.const 8).mul hq)).mul
    ((four.mul hq).mul (((Poly.const 16).mul hq).add (Poly.const 10)))
  exact (((two.mul hr).add one).mul ((calls.mul hx).add (loc.mul hy))).add ((two.mul hr).mul hy)

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
