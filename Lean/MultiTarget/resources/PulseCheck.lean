import PulseCells
import DispatchAdaptiveBounds
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open Control.Structural (Pass Inst tick)
open NormalForm.BitCircuit Hardware QuantumSparseStorage.Reversible
variable {b k d : ℕ}

variable (f : Output p w u → Bool) [NeZero u]
def finalGate (c b : ℕ) (_ : Unit) : Expr (Pin p w u c b 0) :=
  .lut (fun x _ _ => x ^^ f none) (.var (.inr none)) (.bit false) (.bit false)

def scan (c b : ℕ) : (ops : List (Opcode p)) → Net (Pin p w u c b ops.length) Unit
  | [] => .layer (finalGate f c b)
  | op::xs => .seq (.layer (layer f op)) (scan c b xs)

def start (e : Physical.Entry p w) (A : Pass) (i : ℕ) :
    Pin p w u c b k → Expr (Input p w u c n)
  | .inl j => prepare e none j
  | .inr j => .bit (active (clock b A i 0) j)

def network (c b n : ℕ) (e : Physical.Entry p w) (A : Pass) (i : ℕ) (ops : List (Opcode p)) :
    Net (Input p w u c n) Unit := .seq (.layer (start e A i)) (scan f c b ops)

theorem phase_ok {A : Pass} (h : index A ≤ b) : phase (encode b A) = A := by
  cases A <;> simp [index,encode,phase,stopAt] at * <;> omega

variable (V : View p u c) (bits : PortBit p w u c → Bool) (ok : Staged V bits)
include ok

theorem freeze (ops : List (Opcode p)) (s : Status p w u c) (v : Bool) :
    (scan f c b ops).eval (word bits s (latched v)) () = (v ^^ f none) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op xs ih =>
    rw [scan,Net.eval,show (Net.layer (layer (b:=b) (k:=xs.length) f op)).eval
      (word bits s (latched v)) = _ from propagate f V bits ok op s v,ih]

theorem correct (ops : List (Opcode p)) (s : Status p w u c)
    (A : Pass) (i d : ℕ) (ha : index A ≤ b) (hi : d+i ≤ b) :
    (scan f c b ops).eval (word bits s (active (clock b A i d))) () =
      f (replay V ops s A i d) := by
  induction ops generalizing s A i d with
  | nil =>
    change (false ^^ f none) = f none
    simp
  | cons op xs ih =>
    rw [scan,Net.eval]
    rcases s with ⟨r,s⟩|y
    · rw [show (Net.layer (layer (b:=b) (k:=xs.length) f op)).eval
        (word bits (.inl (r,s)) (active (clock b A i d))) = _ from
          arrive f V bits ok op r s _,replay]
      simp only [next,clock,phase_ok ha,stopAt,min_eq_left (show i ≤ b by omega),
        min_eq_left (show d ≤ b by omega)]
      cases eq : pulse A i op (key V op r s) with
      | inl v =>
        change (scan f c b xs).eval (word bits _ (latched (hit f d v))) () = _
        rw [freeze f V bits ok]
        simp [hit]
      | inr t =>
        obtain ⟨B,j,l⟩ := t
        obtain ⟨hl,hs⟩ := pulse_bound eq
        exact ih _ B j (d+l) (hs.trans ha) (by omega)
    · rw [show (Net.layer (layer (b:=b) (k:=xs.length) f op)).eval
        (word bits (.inr y) (active (clock b A i d))) = _ from dead f V bits ok op y _,
        freeze f V bits ok,replay]
      simp

theorem network_ok (e : Physical.Entry p w) (A : Pass) (i : ℕ) (ops : List (Opcode p))
    (x : Physical.Label p w n) (ha : index A ≤ b) (hi : i ≤ b) :
    (network f c b n e A i ops).eval (packed bits e x) () =
      f (run V w ops A i (tags n x)) := by
  have hs : (Net.layer (start (b:=b) (u:=u) (c:=c) (k:=ops.length) e A i)).eval (packed bits e x) =
      word bits (initial p w u c none (tags n x)) (active (clock b A i 0)) := by
    funext j
    cases j with
    | inl j => exact congrFun (prepare_eval bits e none x) j
    | inr => rfl
  rw [network,Net.eval,hs]
  exact correct f V bits ok _ _ _ _ _ ha (by omega)

omit ok in
def stages (c b : ℕ) : (ops : List (Opcode p)) → Device (scan f c b ops).eval
  | [] => single (finalGate f c b)
  | op::xs => (single (layer (k:=xs.length) (b:=b) (c:=c) f op)).prepend (stages c b xs)

omit ok in
def compileGuard (c b n : ℕ) (e : Physical.Entry p w) (A : Pass) (i : ℕ)
    (ops : List (Opcode p)) : Device (network f c b n e A i ops).eval :=
  (single (start (b:=b) (n:=n) (u:=u) (c:=c) (k:=ops.length) e A i)).prepend (stages f c b ops)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
