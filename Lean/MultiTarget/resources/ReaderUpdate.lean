import ReaderGuardKey

/-! Cursor movement, including wrapping the last wire or user back
to zero, is performed in unary. All the other fields of a cursor form
a fixed-profile finite state even when the register bank grows. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet)
open Source.Adaptive.Readout
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u c d : ℕ} {U W C : ℕ → ℕ}

namespace Motion
inductive Shift where
  | home | stay | step

def execute (n i : ℕ) : Shift → ℕ
  | .home => 0
  | .stay => i
  | .step => (i+1)%n

def directions (skip : Bool) (op : Source.Opcode p) : Shift × Shift × Shift × Shift :=
  if skip then (.stay,.stay,.stay,.stay) else
  match op with
  | .home => (.home,.home,.home,.home)
  | .target => (.step,.stay,.stay,.stay)
  | .left => (.stay,.step,.stay,.stay)
  | .right => (.stay,.stay,.step,.stay)
  | .user => (.stay,.stay,.stay,.step)
  | _ => (.stay,.stay,.stay,.stay)

def outcome (op : Source.Opcode p) (x : Fixed p) (y : Source.Reply p) : LocalState p :=
  if x.skip then (x.reply,false,x.latch) else
  match op with
  | .observe => (x.reply,!y.1,x.latch)
  | .challenge | .decap _ | .submit => (y.2,x.skip,x.latch)
  | .flipBit pos => (x.reply,x.skip,Function.update x.latch pos (!(x.latch pos)))
  | .clear => (x.reply,x.skip,fun _ => false)
  | _ => (x.reply,x.skip,x.latch)

theorem step_val {n : ℕ} [NeZero n] (i : Fin n) :
    execute n i.val .step = (i+1).val := by
  change (i.val+1)%n = (i.val+1%n)%n
  rw [Nat.add_mod_mod]

theorem position (s : Source.Cursors p w u) :
    Rank.position s = Rank.position (s.reply,s.skip,s.latch) +
      Source.localCard p*s.user.val + (u*Source.localCard p)*s.right.val +
      ((w+1)*(u*Source.localCard p))*s.left.val +
      ((w+1)*((w+1)*(u*Source.localCard p)))*s.target.val := by
  change Rank.position (s.target,s.left,s.right,s.user,s.reply,s.skip,s.latch) = _
  simp only [Rank.position_pair,Rank.position_fin,Fintype.card_prod,Fintype.card_fin,
    Source.localCard]

theorem exact_step [NeZero u] (op : Source.Opcode p) (z : Key p w u c) (y : Source.Reply p) :
    let m := directions (fixed z).skip op
    let s := Source.updateState op z.1 y
    execute (w+1) z.1.target.val m.1 = s.target.val ∧
    execute (w+1) z.1.left.val m.2.1 = s.left.val ∧
    execute (w+1) z.1.right.val m.2.2.1 = s.right.val ∧
    execute u z.1.user.val m.2.2.2 = s.user.val ∧
    outcome op (fixed z) y = (s.reply,s.skip,s.latch) := by
  dsimp only [fixed,directions,outcome,Source.updateState]
  by_cases h : z.1.skip
  · simp only [ite_eq_left h]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  · simp only [ite_eq_right h]
    cases op <;>
      exact ⟨by first | rfl | exact step_val z.1.target, by first | rfl | exact step_val z.1.left,
        by first | rfl | exact step_val z.1.right, by first | rfl | exact step_val z.1.user,rfl⟩

variable {X : ℕ → Type} {input : ∀ n, X n → List Bool} {k l : ∀ n, X n → List ℕ → ℕ}

def run (n : Counter input d k) (i : Counter input d l) (s : Shift) :
    Counter input d (fun j x r => execute (k j x r) (l j x r) s) := by
  cases s with
  | home => exact Counter.const 0
  | stay => exact i
  | step => exact (i.add (Counter.const 1)).mod n

end Motion

open Motion
def updateRank (p : Profile) (w u : ℕ) (op : Source.Opcode p) (x : Fixed p)
    (t l r v : ℕ) (y : Source.Reply p) : ℕ :=
  let m := directions x.skip op
  Rank.position (outcome op x y) + Source.localCard p * execute u v m.2.2.2 +
    (u*Source.localCard p)*execute (w+1) r m.2.2.1 +
    ((w+1)*(u*Source.localCard p))*execute (w+1) l m.2.1 +
    ((w+1)*((w+1)*(u*Source.localCard p)))*execute (w+1) t m.1

theorem updateRank_eq [NeZero u] (op : Source.Opcode p) (z : Key p w u c) (y : Source.Reply p) :
    updateRank p w u op (fixed z) z.1.target.val z.1.left.val z.1.right.val z.1.user.val y =
      Rank.position (Source.updateState op z.1 y) := by
  obtain ⟨ht,hl,hr,hv,he⟩ := exact_step op z y
  dsimp only [updateRank]
  rw [ht,hl,hr,hv,he,Motion.position]

def readUpdate (a : Source.Family p U W) (sz : Sizes U C)
    (op : Source.Opcode p) (x : Fixed p)
    {d : ℕ} {t l r v : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (ct : Counter (packetInput p U C true) d t) (cl : Counter (packetInput p U C true) d l)
    (cr : Counter (packetInput p U C true) d r) (cv : Counter (packetInput p U C true) d v)
    (y : Source.Reply p) : Counter (packetInput p U C true) d (fun n z s =>
      updateRank p (W n) (U n) op x (t n z s) (l n z s) (r n z s) (v n z s) y) :=
  let m := directions x.skip op
  let u := users sz d p
  let w := span (C:=C) a d
  let L := Counter.const (input:=packetInput p U C true) (d:=d) (Source.localCard p)
  let R := u.mul L
  let B := w.mul R
  let K := w.mul B
  let f := (Counter.const (Rank.position (outcome op x y))).add (L.mul (run u cv m.2.2.2))
  let g := f.add (R.mul (run w cr m.2.2.1))
  (g.add (B.mul (run w cl m.2.1))).add (K.mul (run w ct m.1))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
