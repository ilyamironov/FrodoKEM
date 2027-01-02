import PackedPrintAssembly

/-! Width and signal generators. Each source-width, scratch or clock loop
reuses its body, including nested loops in the history-bank allocation. -/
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
open Streaming.Script (loopTime loopStates)
open Streaming.Box (sizeCap)
open Layer (frame countTime loopCap fixedCost)

structure Ticker (d : ℕ) (f : ℕ → ℕ) where
  script : Streaming.Script blankInput d (fun n _ _ => marks (f n))
  cap : ℕ → ℕ → ℕ
  bound : ∀ n R, script.states + script.time n R ≤ cap n R

namespace Ticker
variable {d : ℕ} {f g : ℕ → ℕ}

def const (k : ℕ) : Ticker d (fun _ => k) where
  script := .fixed (marks k)
  cap _ _ := 2*(k+1)
  bound n R := by
    rw [Streaming.Script.fixed_states,Streaming.Script.fixed_time,Streaming.Box.marks_len,two_mul]

def plus (a : Ticker d f) (b : Ticker d g) : Ticker d (fun n => f n + g n) where
  script := (a.script.append b.script).congr (by intros;exact (List.replicate_add ..).symm)
  cap n R := a.cap n R + b.cap n R
  bound n R := by
    change (a.script.append b.script).states + (a.script.time n R + b.script.time n R) ≤ _
    rw [Streaming.Script.append_states]
    have := a.bound n R
    have := b.bound n R
    omega

def times (q : Unary f) (s : ℕ) (a : Ticker (d+2) g) :
    Ticker d (fun n => s*f n*g n) where
  script := (forCounter (Counter.unary q s) a.script).congr (by
    intro n _ ctx _
    rw [Streaming.Script.iterations_fixed]
    exact (copies_mul _ _ [true] |>.trans (by rw [copies_single];rfl)).symm.trans (copies_single _ _))
  cap n R :=
    let M := a.cap n (frame q s n R)
    loopStates (sizeCap q.machine.states s) M + loopTime (countTime q s n R) R M
  bound n R := by
    let z := forCounter (Counter.unary (d:=d) q s) a.script
    change z.states + z.time n R ≤ _
    unfold z
    rw [Streaming.Script.forCounter_states]
    let B := frame q s n R
    change loopStates (Streaming.Box.findSize q.machine s (α:=Bool)).states a.script.states +
      loopTime (countTime q s n R) R (a.script.time n B) ≤ _
    have hs := Streaming.Box.findSize_le q.machine s
    have le := a.bound n B
    have h₁ : a.script.states ≤ a.cap n B := by omega
    have h₂ : a.script.time n B ≤ a.cap n B := by omega
    dsimp only
    unfold loopStates loopTime Streaming.Script.loopCost
    dsimp only
    gcongr

def cast (a : Ticker d f) (h : ∀ n, f n = g n) : Ticker d g :=
  { a with script := a.script.congr (by intros;rw [h]) }

def size (q : Unary f) : Ticker d f :=
  (times q 1 (const 1)).cast (by intro n;rw [one_mul,mul_one])

def generate (a : Ticker 0 f) : Unary f := a.script.uniform

theorem fits (a : Ticker 0 f) (n : ℕ) :
    BitBudget.Fits a.generate n (a.cap n 0) := by
  have h := a.bound n 0
  change a.script.states ≤ _ ∧ a.script.time n 0 ≤ _
  omega

end Ticker

def lastMove (p : Profile) {d : ℕ} {Γ : Scope} (z : Unary w) :
    At p u c d Γ (fun n _ _ => Assembler.move (p:=p) (Fin.last (w n)) 0 0) :=
  let body := Layer.loop (Γ:=Γ) (d:=d) (u:=u) (c:=c) z 1
    (Layer.fixed (p:=p) [literal .incA])
  ((Layer.fixed [literal .reset]).append body).congr (by
    intro n _ ctx _
    rw [Streaming.Script.iterations_fixed,copies_single,one_mul]
    simp [Assembler.move])

theorem lastMove_meter {d n R : ℕ} {Γ : Scope} (z : Unary w) :
    (lastMove (u:=u) (c:=c) (d:=d) (Γ:=Γ) p z).meter n R ≤
    fixedCost p 1 + loopCap z 1 n R (fixedCost p 1) := by
  let b := Layer.fixed (d:=d+2) (Γ:=nested Γ (fun n => 1*w n)) (u:=u) (c:=c) (p:=p) [literal .incA]
  let i := Layer.fixed (d:=d) (Γ:=Γ) (u:=u) (c:=c) (p:=p) [literal .reset]
  exact (Layer.append_meter i (Layer.loop z 1 b) n R).le.trans <| Nat.add_le_add
    (Layer.fixed_meter _ _ _).le (Layer.loop_meter z 1 b n R _ (Layer.fixed_meter _ _ _).le)

namespace Sparse
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open BitSparse

variable {k : ℕ → ℕ} (a : Source.Family p u v) (scratch : Unary k)
abbrev wires (n : ℕ) := BitSparse.width p (v n) (a.uniform.time n) (k n)

def row (p : Profile) := 1+(addressWidth p+(1+8*p.seedSEBytes))

def widthTicker : Ticker 0 (wires (k:=k) a) :=
  let base := Source.Translate.width p 0 + 1 + 8*p.secBytes + 2*row p
  let entry := 2*row p + Physical.entryWidth p 0
  let head := ((Ticker.const base).plus (Ticker.size a.widthGen)).plus (Ticker.size scratch)
  let tail := Ticker.times a.boundGen 2 ((Ticker.const entry).plus (Ticker.size a.widthGen))
  (head.plus tail).cast (by
    intro n
    dsimp only [base,entry,wires,BitSparse.width,Physical.extra,Physical.tableWidth,Physical.entryWidth,
      Source.Translate.width,row]
    ring)

end Sparse
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
