import SlimFetchStatesRank
import SlimAlphabet
import PublicGenReplay
import PublicControlRead
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 420000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Slim
open UniformCircuit.Routine.Streaming
open Layers
variable {p : Profile} {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
local notation "In" => PacketBits p U C
local notation "L" => a.uniform.machine.Letter

def code (n : ℕ) (k : Fin (U n) → Pub p) : List L :=
  (a.uniform.machine.slim.run n (sourceInput k) (a.uniform.time n)).output

def gen : Uniform (fun _ => sourceInput) (code a) where
  machine := a.uniform.machine.slim
  time := a.uniform.time
  polynomial := a.uniform.polynomial
  generates n k := ⟨(a.uniform.machine.slim_state ..).trans (a.uniform.generates n k).1,rfl⟩

theorem restore (n : ℕ) (k : Fin (U n) → Pub p) :
    (code a n k).map (fun y : L => y.val) = a.code n k :=
  (a.uniform.machine.slim_output ..).trans (a.uniform.generates n k).2

theorem length_eq (n : ℕ) (k : Fin (U n) → Pub p) :
    (code a n k).length = (a.code n k).length := by
  rw [← restore,List.length_map]

theorem fetch_eq (n : ℕ) (k : Fin (U n) → Pub p) (i : ℕ) :
    (code a n k)[i]?.map (fun y : L => y.val) = (a.code n k)[i]? := by
  rw [← restore,List.getElem?_map]

theorem alternatives : Fintype.card (Option L) ≤ 9*a.uniform.machine.states+1 := by
  rw [Fintype.card_option]
  exact Nat.succ_le_succ a.uniform.machine.card_letter

variable {d : ℕ} {v : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

def fetch (idx : Counter In d v) :
    Read In d (fun n z r => (code a n z.1.keys)[v n z r]?) :=
  Read.slimPrefix (X:=fun n => Packet p (U n) (C n))
    (input:=In) (u:=U) (γ:=L) (out:=code a) (src:=fun _ => sourceInput)
    sz.users (8*p.pkBytes) (gen a) (fun _ z => z.1.keys)
    (fun n z => (sourceInput_exact (p:=p) (u:=U n) z.1.keys).trans (Nat.mul_comm (U n) (8*p.pkBytes)))
    (fun _ z => serial_prefix true z) idx

def count (d : ℕ) : Counter In d (fun n z _ => (a.code n z.1.keys).length) :=
  (Layers.sourceLength (ops:=fun n (z : Packet p (U n) (C n)) _ => code a n z.1.keys)
    ((Counter.unary a.boundGen 1).congr
      (g:=fun n _ _ => a.uniform.time n) (by intros; rw [one_mul]))
    (fun n z _ => (gen a).length n z.1.keys)
    (fetch a sz (Counter.reg ⟨1,by omega⟩))).congr (fun n z _ _ => length_eq a n z.1.keys)

def remaining (d : ℕ) : Counter In (d+2)
    (fun i z r => Layers.pending (a.code i z.1.keys).length r) :=
  ((count a sz (d+2)).sub (Counter.const 1)).sub Layers.opcodeIndex

variable {γ : Type} {zero : γ} {pre init last : Layers.Final γ (fun n => Packet p (U n) (C n))}
  {step : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ → Source.Opcode p → Layer γ}

/-- Every case split, including the counter pass, is on the image of
the source transitions. The semantic output is still the old stack. -/
def replayRows
    (first : Row In (d+2) zero (fun n x r => pre n x r.tail.tail))
    (start : Row In (d+2) zero (fun n x r => init n x r.tail.tail))
    (advance : ∀ op, Row In (d+2) zero (fun n x r =>
      step n x r.tail.tail (pending (a.code n x.1.keys).length r) op))
    (finish : Row In d zero last) :
    Layers.Reader In d zero (fun n x r =>
      Layers.program (pre n x r) (init n x r) (step n x r) (a.code n x.1.keys)) last := by
  let i := Counter.reg (input:=In) (d:=d+2) ⟨1,by omega⟩
  let body := Row.select (zero:=zero) (fetch a sz (d:=d+2) opcodeIndex)
    (arms:=fun v n x r => pick (step n x r.tail.tail)
      (pending (a.code n x.1.keys).length r) (v.map (fun y : L => y.val))) (by
      intro v
      cases v with
      | none => exact Row.empty
      | some op => exact advance op.val)
  let row := Row.choose (Read.lt i (Counter.const 1)) first
    (Row.choose (Read.lt i (Counter.const 2)) start body)
  apply Row.reader _ _ finish
  · exact ((count a sz d).add (Counter.const 2)).congr (by
      intros; simp only [Layers.program,List.length_cons,replay_length])
  · exact row.congr (by
      intro n x r _
      rw [program_at,fetch_eq])

end Slim
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
