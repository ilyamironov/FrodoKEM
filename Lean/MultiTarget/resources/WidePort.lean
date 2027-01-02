import UniformPrivate
import UniformTape

/-! Coherent queries on binary work wires. A bundle is static wiring.
The private implementation runs the reversible Horner machine on all
binary inputs, including strings outside the address code. Only the
semantic oracle specification uses extension by zero. -/
namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n q a b : ℕ}

structure Bundle (n a b : ℕ) where
  addr : Fin a ↪ Fin n
  reply : Fin b ↪ Fin n
  apart : ∀ i j, addr i ≠ reply j

abbrev Bus (p : Profile) (n : ℕ) := Bundle n (bits p) (p.secBytes*8)

namespace Bundle
variable (bus : Bundle n a b) (f : Bits a → Bits b)

def update (x : Bits n) : Bits n :=
  Function.extend bus.reply (QROM.wordXor (x ∘ bus.reply) (f (x ∘ bus.addr))) x

theorem get (x : Bits n) (i : Fin b) :
    bus.update f x (bus.reply i) = (x (bus.reply i) ^^ f (x ∘ bus.addr) i) :=
  bus.reply.injective.extend_apply _ _ _

theorem outside (x : Bits n) (j : Fin n) (off : ∀ i, bus.reply i ≠ j) :
    bus.update f x j = x j := Function.extend_apply' _ _ _ (not_exists.mpr off)

theorem stable (x : Bits n) : bus.update f x ∘ bus.addr = x ∘ bus.addr := by
  funext i
  exact bus.outside f x _ (fun j => (bus.apart i j).symm)

theorem twice (x : Bits n) : bus.update f (bus.update f x) = x := by
  funext j
  by_cases inb : ∃ i, bus.reply i = j
  · obtain ⟨i,rfl⟩ := inb
    rw [get,stable,get]; cases f (x ∘ bus.addr) i <;> simp
  · rw [outside _ _ _ _ (not_exists.mp inb),outside _ _ _ _ (not_exists.mp inb)]

def gate (p : Profile) : Unitary (Register p n) :=
  let g := fun x : Register p n => (x.1,bus.update f x.2)
  have inv : Function.Involutive g := fun _ => Prod.ext rfl (bus.twice f _)
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mk g g inv inv)

theorem apply_gate (x : Register p n) (ψ : State (Register p n)) :
    bus.gate f p ψ x = ψ (x.1,bus.update f x.2) := rfl

theorem update_eq (x y : Bits n)
    (reply : ∀ i, y (bus.reply i) = (x (bus.reply i) ^^ f (x ∘ bus.addr) i))
    (away : ∀ j, (∀ i, bus.reply i ≠ j) → y j = x j) :
    bus.update f x = y := by
  funext j
  by_cases inb : ∃ i, bus.reply i = j
  · obtain ⟨i,rfl⟩ := inb
    rw [reply,get]
  · rw [away _ (not_exists.mp inb),outside _ _ _ _ (not_exists.mp inb)]

theorem pull (x y : Register p n) (head : x.1 = y.1)
    (reply : ∀ i, y.2 (bus.reply i) = (x.2 (bus.reply i) ^^ f (x.2 ∘ bus.addr) i))
    (away : ∀ j, (∀ i, bus.reply i ≠ j) → y.2 j = x.2 j)
    (ψ : State (Register p n)) : bus.gate f p ψ y = ψ x := by
  rw [apply_gate,← head,← bus.update_eq f x.2 y.2 reply away,twice]

end Bundle

variable (bus : Bus p n) (h : Tape p) (c : Coins p q)

/-- Logical extension for an arbitrary private tape, used only to state
the refinement on the coded subspace. Off-code answers are immaterial. -/
def specification : Bits (bits p) → Bits (p.secBytes*8) :=
  Function.extend (privateAddr p) (privateCode p ∘ h) (fun _ _ => false)

def tapeGate : Unitary (Register p n) := bus.gate (specification h) p

/-- Two costed sweeps over the coefficient bank with a copy between
the sweeps. The input and destination can be in superposition. -/
def machine (x : Bits (bits p)) (y : Bits (p.secBytes*8)) :=
  Horner.measured p (fun i => bit (x i)) (fun j => (basis p).equivFun (c j)) y 0

def answer (x : Bits (bits p)) := (machine c x (fun _ => false)).1.1
def privateGate : Unitary (Register p n) := bus.gate (answer c) p

theorem measured (x : Bits (bits p)) (y : Bits (p.secBytes*8)) :
    (machine c x y).1 = (QROM.wordXor y (answer c x),0) ∧
    (machine c x y).2 = 2*reversibleGates (basis p) (2*q) + p.secBytes*8 := by
  refine ⟨?_,Horner.measured_gates ..⟩
  simp only [machine,answer,Horner.measured,Horner.sweep_eq,Bool.false_eq_true,ite_false,ite_true,
    Horner.reverse_forward]
  simp only [Prod.mk.injEq,true_and,and_true]; funext j; simp [QROM.wordXor]

theorem answer_ok (a : Figure5QuantumCPA.Addr p) :
    answer c (privateAddr p a) = privateCode p (eval c a) := by
  have eq := congrArg Prod.fst (Horner.run_checked c a (fun _ => false)).1
  funext i
  exact (congrFun eq i).trans (Bool.false_xor _)

theorem tape_pull (x y : Register p n) (a : Figure5QuantumCPA.Addr p)
    (ha : ∀ i, x.2 (bus.addr i) = privateAddr p a i) (head : x.1 = y.1)
    (reply : ∀ i, y.2 (bus.reply i) = (x.2 (bus.reply i) ^^ privateCode p (h a) i))
    (away : ∀ j, (∀ i, bus.reply i ≠ j) → y.2 j = x.2 j)
    (ψ : State (Register p n)) : tapeGate bus h ψ y = ψ x := by
  apply bus.pull _ x y head _ away
  rw [show x.2 ∘ bus.addr = privateAddr p a from funext ha,specification,
    (privateAddr p).injective.extend_apply]
  exact reply

theorem private_pull (x y : Register p n) (a : Figure5QuantumCPA.Addr p)
    (ha : ∀ i, x.2 (bus.addr i) = privateAddr p a i) (head : x.1 = y.1)
    (reply : ∀ i, y.2 (bus.reply i) = (x.2 (bus.reply i) ^^ privateCode p (eval c a) i))
    (away : ∀ j, (∀ i, bus.reply i ≠ j) → y.2 j = x.2 j)
    (ψ : State (Register p n)) : privateGate bus c ψ y = ψ x := by
  apply bus.pull _ x y head _ away
  rw [show x.2 ∘ bus.addr = privateAddr p a from funext ha,answer_ok]
  exact reply

/-- The physical gate gets its actual output from the costed machine,
restores scratch and leaves the address wires unchanged on all inputs. -/
theorem physical (x : Register p n) (ψ : State (Register p n)) :
    let r := machine c (x.2 ∘ bus.addr) (x.2 ∘ bus.reply)
    let y := Function.extend bus.reply r.1.1 x.2
    privateGate bus c ψ x = ψ (x.1,y) ∧
    y ∘ bus.addr = x.2 ∘ bus.addr ∧ r.1.2 = 0 ∧
    r.2 ≤ queryWork q (bits p) ∧ Horner.scratch p (2*q) ≤ queryWork q (bits p) := by
  dsimp only
  rw [(measured c _ _).1,(measured c _ _).2]
  exact ⟨rfl,bus.stable _ _,rfl,hash_cost p q,
    (Horner.scratch_bound p _).trans (by have := hash_cost p q; omega)⟩

end
end Frodo.Security.SeedOnly.UniformGate.WidePort
