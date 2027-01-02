import Polynomial
import Mathlib.Tactic.GCongr

/-! Concrete resource accounting for a family of profiles. The coefficients
of the generator bound are supplied once, outside the profile quantifier.
The scale counts lengths and source resources. It never includes the number
of possible assignments to a register, or the output width of the compiler. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitBudget
open Frodo.Security.Simulation

/-- Coefficients in increasing degree, evaluated by Horner's rule. -/
def eval : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

theorem eval_poly (cs : List ℕ) {s : ℕ → ℕ} (h : Poly s) :
    Poly (fun i => eval cs (s i)) := by
  induction cs with
  | nil => exact Poly.const 0
  | cons c cs ih => exact (Poly.const c).add (h.mul ih)

/-- Raw counters from the parser, machine and primitive accounting.
The first six are obligations on a particular implementation. -/
structure Bill where
  setupTime : ℕ
  setupSpace : ℕ
  emitTime : ℕ
  emitSpace : ℕ
  clock : ℕ
  wires : ℕ
  inputBits : ℕ
  slots : ℕ
  drawBits : ℕ
  rows : ℕ
  rowCost : ℕ
  address : ℕ
  field : ℕ
  port : ℕ
  probes : ℕ
  log : ℕ
  window : ℕ

namespace Bill
variable (b : Bill)

def token := 23 + 2*b.port + 3*(b.wires+1) + 5 + (b.clock+1)
def queries := (2*b.window-1)*(10*b.clock+7)
def coins := 2*b.queries*b.field
def localGates := (25*b.port+4) + (2*b.probes+6*(b.port+b.wires+1)+9)
def horner := 2*(2*b.queries*(6*b.field^3 + 2*b.field^2 + 3*b.field)) + b.field
def unit := b.localGates + b.horner

def front := b.emitTime + b.inputBits + b.slots + b.drawBits +
  b.clock*(4*b.token) + b.field^3 + 1 + b.rows*b.rowCost

def store := b.emitSpace + b.clock*b.token + b.inputBits + b.drawBits +
  b.field^3 + 1 + b.address

def time := b.setupTime + (b.front + b.log + b.coins + b.localGates +
  (b.queries + 2*b.window)*b.unit)
def space := b.setupSpace + (b.store + b.log + b.coins + b.unit)

/-- The actual machines pay for their control states and output alphabet
in the space entries. A bound on the number of emitted tokens alone cannot
discharge this condition. -/
structure Implementation (g : ℕ) : Prop where
  setup : b.setupTime ≤ g
  auxiliary : b.setupSpace ≤ g
  emit : b.emitTime ≤ g
  memory : b.emitSpace ≤ g
  clock : b.clock ≤ g
  width : b.wires ≤ g

structure Lengths (s : ℕ) : Prop where
  input : b.inputBits ≤ s
  slots : b.slots ≤ s
  draw : b.drawBits ≤ s
  rows : b.rows ≤ s
  rowCost : b.rowCost ≤ s
  address : b.address ≤ s
  field : b.field ≤ s
  port : b.port ≤ s
  probes : b.probes ≤ s
  log : b.log ≤ s
  window : b.window ≤ s

def upper (s g : ℕ) : Bill := ⟨g,g,g,g,g,g,s,s,s,s,s,s,s,s,s,s,s⟩

set_option maxHeartbeats 600000 in
theorem bound {s g : ℕ} (h : b.Implementation g) (k : b.Lengths s) :
    b.time ≤ (upper s g).time ∧ b.space ≤ (upper s g).space := by
  rcases h with ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩
  rcases k with ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉,u₁₀,u₁₁⟩
  have tok : b.token ≤ (upper s g).token := by unfold token; dsimp only [upper]; gcongr
  have q : b.queries ≤ (upper s g).queries := by unfold queries; dsimp only [upper]; gcongr
  have lg : b.localGates ≤ (upper s g).localGates := by unfold localGates; dsimp only [upper]; gcongr
  have coinsLe : b.coins ≤ (upper s g).coins := by unfold coins; gcongr; assumption
  have hash : b.horner ≤ (upper s g).horner := by unfold horner; gcongr <;> assumption
  have step := Nat.add_le_add lg hash
  change b.unit ≤ (upper s g).unit at step
  have f : b.front ≤ (upper s g).front := by unfold front; gcongr <;> assumption
  have m : b.store ≤ (upper s g).store := by unfold store; gcongr <;> assumption
  constructor
  · unfold time; gcongr <;> assumption
  · unfold space; gcongr <;> assumption

theorem upper_poly {s g : ℕ → ℕ} (hs : Poly s) (hg : Poly g) :
    Poly (fun i => (upper (s i) (g i)).time) ∧
    Poly (fun i => (upper (s i) (g i)).space) := by
  have tokenP := ((((Poly.const 23).add ((Poly.const 2).mul hs)).add
    ((Poly.const 3).mul (hg.add (Poly.const 1)))).add (Poly.const 5)).add (hg.add (Poly.const 1))
  have twice := (Poly.const 2).mul hs
  have q := (twice.sub (g:=fun _ => 1)).mul (((Poly.const 10).mul hg).add (Poly.const 7))
  have coinsP := ((Poly.const 2).mul q).mul hs
  have loc := (((Poly.const 25).mul hs).add (Poly.const 4)).add
    ((twice.add ((Poly.const 6).mul ((hs.add hg).add (Poly.const 1)))).add (Poly.const 9))
  have cost := (((Poly.const 6).mul (hs.pow 3)).add
    ((Poly.const 2).mul (hs.pow 2))).add ((Poly.const 3).mul hs)
  have hash := ((Poly.const 2).mul (((Poly.const 2).mul q).mul cost)).add hs
  have f := ((((((hg.add hs).add hs).add hs).add (hg.mul ((Poly.const 4).mul tokenP))).add
    (hs.pow 3)).add (Poly.const 1)).add (hs.mul hs)
  have m := (((((hg.add (hg.mul tokenP)).add hs).add hs).add (hs.pow 3)).add (Poly.const 1)).add hs
  exact ⟨hg.add ((((f.add hs).add coinsP).add loc).add ((q.add twice).mul (loc.add hash))),
    hg.add (((m.add hs).add coinsP).add (loc.add hash))⟩

/-- One coefficient list must work over the whole sequence. -/
theorem varying (cs : List ℕ) {s : ℕ → ℕ} (hs : Poly s) (bills : ℕ → Bill)
    (lengths : ∀ i, (bills i).Lengths (s i))
    (paid : ∀ i, (bills i).Implementation (eval cs (s i))) :
    Poly (fun i => (bills i).time) ∧ Poly (fun i => (bills i).space) := by
  obtain ⟨t,m⟩ := upper_poly hs (eval_poly cs hs)
  exact ⟨t.of_le (fun i => ((bills i).bound (paid i) (lengths i)).1),
    m.of_le (fun i => ((bills i).bound (paid i) (lengths i)).2)⟩
end Bill
end Frodo.Security.SeedOnly.UniformGate.BitBudget
