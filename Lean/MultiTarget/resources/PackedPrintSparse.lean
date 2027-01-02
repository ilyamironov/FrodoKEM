import PackedPrintWidth

/-! Five-reader interface for the sparse layout. Signal motion, width,
token capacity, and all pass/probe loops are synthesized by the compiler.
The reader code can depend on the public packet and the live indices.
The cost test below uses only the components, never the final machine. -/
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
set_option maxHeartbeats 180000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open QuantumChallengeCell QuantumSparseStorage.SlotGates
open Layer (frame loopCap fixedCost)
open BitContract (size Allowed ceiling)
open Streamed (allowance)
open BitBudget (Fits)
variable {k : ℕ → ℕ} {a : Source.Family p u v} {X : Type}

namespace Sparse

structure Readers (a : Source.Family p u v) (out : BitSparse.Output p u c v k a) where
  boot : At p u c 2 (ticksScope a root) (fun n z r => ins ((out n z).step .boot (atReg 1 r)))
  pre : At p u c 4 (ticksScope a (probesScope a))
    (fun n z r => ins ((out n z).step (.pre (atReg 3 r)) (atReg 1 r)))
  test : At p u c 2 (probesScope a) (fun n z r => ins ((out n z).read (some (atReg 1 r))))
  post : At p u c 4 (ticksScope a (probesScope a))
    (fun n z r => ins ((out n z).step (.post (atReg 3 r)) (atReg 1 r)))
  tail : At p u c 0 root (fun n z _ => ins ((out n z).read none))

namespace Readers
variable {out : BitSparse.Output p u c v k a} (r : Readers a out) (scratch : Unary k)

def plan : Plan a (BitSparse.blocks a out) :=
  let w := (widthTicker a scratch).generate
  ⟨Layer.fixed [],r.boot,r.pre,r.test,r.post,lastMove p w,r.tail,lastMove p w⟩

def target := (r.plan scratch).target (widthTicker a scratch).generate

def probeCap (n R : ℕ) :=
  let g := a.boundGen
  let z := (widthTicker a scratch).generate
  fixedCost p 2 + loopCap g 4 n R (r.pre.meter n (frame g 4 n R)) +
  fixedCost p 1 + r.test.meter n R + fixedCost p 1 +
  loopCap g 4 n R (r.post.meter n (frame g 4 n R)) +
  (fixedCost p 1 + loopCap z 1 n R (fixedCost p 1)) + fixedCost p 1

def emitCap (n : ℕ) :=
  let g := a.boundGen
  let z := (widthTicker a scratch).generate
  fixedCost p 1 + (fixedCost p 0 + loopCap g 4 n 0 (r.boot.meter n (frame g 4 n 0))) +
    (loopCap g 2 n 0 (r.probeCap scratch n (frame g 2 n 0)) + fixedCost p 2) +
    r.tail.meter n 0 + (fixedCost p 1 + loopCap z 1 n 0 (fixedCost p 1))

def cap (s : Sizes u c) (n : ℕ) :=
  s.users.machine.states + s.users.time n + s.caps.machine.states + s.caps.time n +
  a.boundGen.machine.states + a.boundGen.time n + (widthTicker a scratch).cap n 0 +
  r.emitCap scratch n

theorem capacity (n : ℕ) :
    (r.target scratch).clock n =
    1 + 4*a.uniform.time n*r.boot.ticks n +
      (2*a.uniform.time n * (2 + 4*a.uniform.time n*r.pre.ticks n +
        1 + r.test.ticks n + 1 + 4*a.uniform.time n*r.post.ticks n +
        (1 + wires (k:=k) a n) + 1) + 2) + r.tail.ticks n +
      (1 + wires (k:=k) a n) := by
  change 1 + (0 + 4*a.uniform.time n*r.boot.ticks n) +
      (2*a.uniform.time n * (2 + 4*a.uniform.time n*r.pre.ticks n +
        1 + r.test.ticks n + 1 + 4*a.uniform.time n*r.post.ticks n +
        (1 + 1*wires (k:=k) a n*1) + 1) + 2) + r.tail.ticks n +
      (1 + 1*wires (k:=k) a n*1) = _
  rw [zero_add,one_mul,mul_one]

theorem probe_bound (n R : ℕ) : (r.plan scratch).probeCost n R ≤ r.probeCap scratch n R := by
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (lastMove_meter (p:=p) (u:=u) (c:=c) (Γ:=probesScope a) (d:=2) (n:=n) (R:=R)
      (widthTicker a scratch).generate) _) _

theorem emit_bound (n : ℕ) : (r.plan scratch).cost n ≤ r.emitCap scratch n := by
  have hc := r.probe_bound scratch n (frame a.boundGen 2 n 0)
  have h₀ := (Layer.fixed_meter (p:=p) (u:=u) (c:=c) (Γ:=root) (d:=0) [] n 0).le
  have hz := lastMove_meter (p:=p) (u:=u) (c:=c) (Γ:=root) (d:=0) (n:=n) (R:=0)
    (widthTicker a scratch).generate
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_right h₀ _) _) (Nat.add_le_add_right ?_ _)) _) hz
  unfold loopCap Streaming.Script.loopStates Streaming.Script.loopTime Streaming.Script.loopCost
  dsimp only
  gcongr

private theorem compareCosts (u₁ u₂ c₁ c₂ a₁ a₂ w₁ w₂ y₁ y₂ z₁ z₂ W E : ℕ)
    (em : y₁ + z₁ + y₂ + z₂ ≤ E) (wi : w₁ ≤ W ∧ w₂ ≤ W) :
    max (max (max u₁ u₂) (max c₁ c₂))
      (max (max (max a₁ a₂) (max y₁ y₂)) (max (max w₁ w₂) (max z₁ z₂))) ≤
      u₁ + u₂ + c₁ + c₂ + a₁ + a₂ + W + E := by simp only [max_le_iff];omega

private theorem fromLayer {b : Routed.Blocks p u c w}
    (L : At p u c 0 root (fun n z _ => Routed.words a b n z))
    (width : Unary w) (s : Sizes u c) (n W E : ℕ)
    (printBound : L.meter n 0 ≤ E) (widthBound : Fits width n W) :
    let printer : Streamed.Printer a b :=
      ⟨(L.body.congr (fun n z ctx _ => (L.spec n z ctx trivial).1)).uniform,
        width,L.ticks,L.clock.uniform,fun n z => (L.spec n z [] trivial).2⟩
    Streamed.meter s a (Streamed.target a b printer) n ≤
      s.users.machine.states + s.users.time n + s.caps.machine.states + s.caps.time n +
      a.boundGen.machine.states + a.boundGen.time n + W + E :=
  compareCosts _ _ _ _ _ _ _ _ L.body.states (L.body.time n 0) L.clock.states (L.clock.time n 0)
    _ _ printBound widthBound

theorem meter_bound (s : Sizes u c) (n : ℕ) :
    Streamed.meter s a (r.target scratch) n ≤ r.cap scratch s n :=
  fromLayer (b:=BitSparse.blocks a out) (a:=a) (r.plan scratch).assembled
    (widthTicker a scratch).generate s n _ _
    (((r.plan scratch).assembled_le n).trans (r.emit_bound scratch n)) ((widthTicker a scratch).fits n)

theorem machines (s : Sizes u c) (cs : List ℕ) (n : ℕ)
    (le : r.cap scratch s n ≤ BitBudget.eval cs (size (caps:=c) a n)) :
    Streamed.Machines s a (r.target scratch) cs n :=
  (Streamed.meter_iff _ _ _ _ _).mpr ((r.meter_bound scratch s n).trans le)

variable [LinearOrder (Derive p)] [∀ i, NeZero (u i)] [∀ i, NeZero (c i)]
  (s : Sizes u c) (cx : Address (Derive p) (addressWidth p)) (base : X → Ietf.Primitives)

theorem preservation (valid : ∀ i, BitSparse.CorrectAt cx a out i)
    (l : ℕ → ℕ) (h : Poly fun n => 2^l n) :
    (∀ i, Streamed.Corresponds a base i (r.target scratch)) ∧
    Poly (Streamed.time s a (r.target scratch) l) ∧
    Poly (Streamed.space s a (r.target scratch) l) :=
  ⟨fun i => Streamed.corresponds a base _ _ i (BitSparse.checked cx a out base i (valid i)),
    Streamed.bounds s a _ l h⟩

theorem output (i : ℕ) (checks : BitSparse.CorrectAt cx a out i)
    (x : X) (T : Table p) (z : Shared.Input p (u i) (c i)) (mode : Public.Mode) :
    let m := r.target scratch
    let budget := ceiling (caps:=c) a (allowance [r.cap scratch s i]) i
    setupTest a c i (base x) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode =
      (fullMachine (m.code (probes a i) i (ofBase p (base x))) z).output T mode ∧
    ∀ l, Allowed (probes a i) l → ∀ A v (j : Fin (2^l)) (_ : Coins p (m.bound i l)),
      setupTime s a i + m.runTime (probes a i) i l j A v ≤ budget.time ∧
      setupSpace s a i + m.allocated i (probes a i) l ≤ budget.space :=
  Streamed.sparse_output s a base cx out ((r.plan scratch).printer (widthTicker a scratch).generate)
    [r.cap scratch s i] i checks (r.machines scratch s _ i (by simp [BitBudget.eval])) x T z mode

end Readers
end Sparse
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
