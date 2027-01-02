import CoherentReplay
import CoherentPayload
/-! The dynamic fields of a submission, response and restoration are
projections. Neither the address nor either packet field is enumerated. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open Control.Structural (Pass Inst tick)
open Pulse (Code Output Effect Time clock phase latched)
open Hardware QuantumSparseStorage.Reversible
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k b : ℕ}

open Pulse.Payload (Pin)
abbrev Channel (p : Profile) (w u b : ℕ) := Time b ⊕ Pin p w u b

def coded (x : Output p w u) (b : ℕ) : Channel p w u b → Bool
  | .inl _ => false
  | .inr j => Pulse.Payload.encode b x j ^^ Pulse.Payload.encode b none j

def running (t : Time b) : Channel p w u b → Bool
  | .inl r => decide (r = t)
  | .inr _ => false

def signal (l : ℕ) (f : Effect p w u) : Channel p w u b → Bool :=
  match f with
  | .inl v => coded (Pulse.emit l v) b
  | .inr (B,j,m) => running (clock b B j (l+m))

def rawField (a : Option (Cipher p)) (pre : Bool) (l : ℕ) :
    Pin p w u b → Gate p w u c (k+1)
  | .inl i => .bit (decide (i = if pre then 15 else 17))
  | .inr (.inl i) => .bit (decide (i.val = if pre then l else 0))
  | .inr (.inr (.inr (.inr (.inl i)))) => .var (.reg (.user i))
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => payload a i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) =>
     if pre then .bit false else .var (.tag 0 (.inr (.inl i)))
  | _ => .bit false

def pin (i : Fin (8*p.secBytes)) : Fin (replyWidth p) :=
  ⟨i.val+1, by unfold replyWidth; omega⟩

def rawReply : Pin p w u b → Gate p w u c (k+1)
  | .inl i => .bit (decide (i = 19))
  | .inr (.inl i) => .bit (decide (i.val = 0))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) =>
      .var (.tag 1 (.inr (.inr (pin (p:=p) i))))
  | _ => .bit false

def liftOut (f : Pin p w u b → Gate p w u c (k+1)) :
    Channel p w u b → Gate p w u c (k+1)
  | .inl _ => .bit false
  | .inr j => .lut (fun x _ _ => x ^^ Pulse.Payload.encode b none j) (f j) (.bit false) (.bit false)

variable (d : Public p u c) (r : Cursors p w u) (s : Store p u c)
    (a : Option (Cipher p)) (l : ℕ)

theorem rawSel_ok (j : Pin p w u b) :
    (rawField (k:=k) a true l j).eval (live d r s) =
      Pulse.Payload.encode b (some (.select r.user (a.getD (ciphertext r.latch)),l)) j := by
  rcases j with j|j|⟨i,j⟩|⟨i,j⟩|j|j|j|j
  all_goals first | rfl | exact payload_ok d r s a _ | simp [rawField,Pulse.Payload.encode,
    Pulse.Payload.parts,Pulse.Payload.describe,Expr.eval]

theorem rawRes_ok (x : Option (Derive p)) (hx : s.log.head? = some (.selection x))
    (j : Pin p w u b) :
    (rawField (k:=k) a false l j).eval (live d r s) =
      Pulse.Payload.encode b (some (.response r.user (a.getD (ciphertext r.latch)) x,0)) j := by
  have h : s.log[0]? = some (.selection x) := by rw [← hx]; cases s.log <;> rfl
  rcases j with j|j|⟨i,j⟩|⟨i,j⟩|j|j|j|j
  all_goals first | rfl | exact payload_ok d r s a _ | simp [rawField,Pulse.Payload.encode,
    Pulse.Payload.parts,Pulse.Payload.describe,Expr.eval,live,h,tagBit]

theorem field_reply (v : Field p) (i : Fin (8*p.secBytes)) :
    decapBits (some v) (pin (p:=p) i) = bytes _ v i := by
  change (true :: Figure5Wire.field v)[i.val+1]?.getD false = _
  rw [← MatrixOracle.Demand.Binary.bytes_bits]
  simp

theorem rawReply_ok (x : Field p) (hx : s.log.tail.head? = some (.reply x))
    (j : Pin p w u b) :
    (rawReply (k:=k) j).eval (live d r s) =
      Pulse.Payload.encode b (some (.restore x,0)) j := by
  have h : s.log[1]? = some (.reply x) := by
    rw [← hx]
    cases s.log with
    | nil => rfl
    | cons y ys => cases ys <;> rfl
  rcases j with j|j|⟨i,j⟩|⟨i,j⟩|j|j|j|j
  all_goals first | rfl | simp [rawReply,Pulse.Payload.encode,
    Pulse.Payload.parts,Pulse.Payload.describe,Expr.eval,live,h,tagBit,field_reply]

theorem lift_ok (f : Pin p w u b → Gate p w u c (k+1)) (v : Output p w u)
    (h : ∀ j, (f j).eval (live d r s) = Pulse.Payload.encode b v j)
    (j : Channel p w u b) : (liftOut f j).eval (live d r s) = coded v b j := by
  cases j <;> simp [liftOut,coded,Expr.eval,h]

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
