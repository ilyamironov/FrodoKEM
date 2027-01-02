import StreamRouted
import StreamPacket
import PackedPrintCost
import BitEncoding

/-! Compositional binary printers. A layer compiles to two real
transducers. One reads the serial packet and writes bits of the program.
The other reads no packet and writes one mark per available token. A loop
can use either its ascending index or its descending index. Bounds on
addresses need only hold on reachable loop registers. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)

abbrev Scope := ℕ → List ℕ → Prop
def root : Scope := fun _ _ => True

def nested (Γ : Scope) (q : ℕ → ℕ) : Scope
  | n, r::j::ctx => Γ n ctx ∧ r+j+1 = q n
  | _, _ => False

abbrev PacketBits (p : Profile) (u c : ℕ → ℕ) :=
  fun n => @serial p (u n) (c n) true
abbrev Words (p : Profile) (u c : ℕ → ℕ) :=
  ∀ n, Packet p (u n) (c n) → List ℕ → List (Token p)
abbrev blankInput := fun (_ : ℕ) (_ : Unit) => ([] : List Bool)

structure Layer (d : ℕ) (Γ : Scope) (f : Words p u c) where
  bits : ∀ n, Packet p (u n) (c n) → List ℕ → List Bool
  body : Streaming.Script (PacketBits p u c) d bits
  ticks : ℕ → ℕ
  clock : Streaming.Script blankInput d (fun n _ _ => marks (ticks n))
  spec : ∀ n z r, Γ n r → bits n z r = encode (f n z r) ∧ (f n z r).length ≤ ticks n

namespace Layer
variable {d : ℕ} {Γ : Scope} {f g : Words p u c}

def meter (a : Layer d Γ f) (n R : ℕ) :=
  a.body.states + a.clock.states + a.body.time n R + a.clock.time n R

def congr (a : Layer d Γ f) (e : ∀ n z r, Γ n r → f n z r = g n z r) :
    Layer d Γ g :=
  { a with spec := fun n z r h => by rw [← e _ _ _ h];exact a.spec _ _ _ h }

def fixed (ts : List (Token p)) : Layer (u:=u) (c:=c) d Γ (fun _ _ _ => ts) where
  bits := fun _ _ _ => encode ts
  body := .fixed (encode ts)
  ticks := fun _ => ts.length
  clock := .fixed (marks ts.length)
  spec _ _ _ _ := ⟨rfl,le_rfl⟩

def fixedCost (p : Profile) (k : ℕ) := 2*(k*(23+2*portWidth p)+k+2)

theorem fixed_meter (ts : List (Token p)) (n R : ℕ) :
    (fixed (u:=u) (c:=c) (d:=d) (Γ:=Γ) ts).meter n R = fixedCost p ts.length := by
  simp only [fixed,meter,Streaming.Script.fixed_states,Streaming.Script.fixed_time,
    encoded_size,Streaming.Box.marks_len,fixedCost]
  omega

def append (a : Layer d Γ f) (b : Layer d Γ g) :
    Layer d Γ (fun n z r => f n z r ++ g n z r) where
  bits n z r := a.bits n z r ++ b.bits n z r
  body := a.body.append b.body
  ticks n := a.ticks n + b.ticks n
  clock := (a.clock.append b.clock).congr (by intros;exact (List.replicate_add ..).symm)
  spec n z r h := by
    obtain ⟨e,le⟩ := a.spec n z r h
    obtain ⟨e',le'⟩ := b.spec n z r h
    rw [e,e',List.length_append]
    exact ⟨List.flatMap_append.symm,Nat.add_le_add le le'⟩

theorem append_meter (a : Layer d Γ f) (b : Layer d Γ g) (n R : ℕ) :
    (a.append b).meter n R = a.meter n R + b.meter n R := by
  change (a.body.append b.body).states + (a.clock.append b.clock).states +
    (a.body.time n R + b.body.time n R) + (a.clock.time n R + b.clock.time n R) = _
  rw [Streaming.Script.append_states, Streaming.Script.append_states]
  unfold meter
  omega

variable {q : ℕ → ℕ} (h : Unary q) (s : ℕ)

private theorem iterate (a : Layer (d+2) (nested Γ (fun n => s*q n)) f)
    (n : ℕ) (z : Packet p (u n) (c n)) (r : List ℕ) (ok : Γ n r)
    (i k : ℕ) (count : k+i = s*q n) :
    iterations (a.bits n z) r i k = encode (iterations (f n z) r i k) ∧
    (iterations (f n z) r i k).length ≤ k * a.ticks n := by
  induction k generalizing i with
  | zero => simp [iterations,encode]
  | succ k ih =>
    obtain ⟨e,le⟩ := ih (i+1) (by omega)
    obtain ⟨e',le'⟩ := a.spec n z (k::i::r) ⟨ok,by dsimp only;omega⟩
    rw [iterations,iterations,e,e',List.length_append,Nat.succ_mul,Nat.add_comm _ (a.ticks n)]
    exact ⟨List.flatMap_append.symm,Nat.add_le_add le' le⟩

def loop (a : Layer (d+2) (nested Γ (fun n => s*q n)) f) :
    Layer d Γ (fun n z r => iterations (f n z) r 0 (s*q n)) where
  bits n z r := iterations (a.bits n z) r 0 (s*q n)
  body := forCounter (Counter.unary h s) a.body
  ticks n := s*q n*a.ticks n
  clock := (forCounter (Counter.unary h s) a.clock).congr (by
    intro n _ ctx _
    rw [Streaming.Script.iterations_fixed]
    exact (copies_mul _ _ [true] |>.trans (by rw [copies_single];rfl)).symm.trans (copies_single _ _))
  spec n z r ok := iterate s a n z r ok 0 (s*q n) rfl

open Streaming.Script (loopTime loopStates loopSize)
open Streaming.Box (sizeCap countCost)
def countTime (n R : ℕ) :=
  countCost n (h.time n) (Streaming.reserve s n (h.time n) (q n) 0 R) + s*q n

def frame (n R : ℕ) := loopSize (countTime h s n R) R

def loopCap (n R M : ℕ) :=
  2*loopStates (sizeCap h.machine.states s) M + 2*loopTime (countTime h s n R) R M

private theorem major {a b k t R M c : ℕ} (x : c ≤ k) (y : a+b ≤ M) :
    loopStates c a + loopTime t R b ≤ loopStates k M + loopTime t R M := by
  have : a ≤ M := by omega
  have : b ≤ M := by omega
  unfold loopStates loopTime Streaming.Script.loopCost
  dsimp only
  gcongr

theorem loop_meter (a : Layer (d+2) (nested Γ (fun n => s*q n)) f) (n R M : ℕ)
    (le : a.meter n (frame h s n R) ≤ M) :
    (loop h s a).meter n R ≤ loopCap h s n R M := by
  have ct := Streaming.Box.findSize_le h.machine s
  let B := frame h s n R
  unfold meter at le
  have bt := major (t:=countTime h s n R) (R:=R) ct
    (show a.body.states+a.body.time n B ≤ M by unfold B;omega)
  have cl := major (t:=countTime h s n R) (R:=R) ct
    (show a.clock.states+a.clock.time n B ≤ M by unfold B;omega)
  let b := forCounter (Counter.unary (d:=d) h s) a.body
  let z := forCounter (Counter.unary (d:=d) h s) a.clock
  change b.states + z.states + b.time n R + z.time n R ≤ _
  unfold b z loopCap
  rw [Streaming.Script.forCounter_states, Streaming.Script.forCounter_states]
  change loopStates (Streaming.Box.findSize h.machine s (α:=Bool)).states a.body.states +
    loopStates (Streaming.Box.findSize h.machine s (α:=Bool)).states a.clock.states +
    loopTime (countTime h s n R) R (a.body.time n B) +
    loopTime (countTime h s n R) R (a.clock.time n B) ≤ _
  omega

end Layer
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
