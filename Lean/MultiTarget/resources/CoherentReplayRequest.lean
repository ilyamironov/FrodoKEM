import CoherentReplayFields

/-! Four ticks per allowed request. A denied request consumes
no ticks. Testing the second record is independent of its contents. -/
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

def found (t : Fin (2*(k+1)+2)) : Gate p w u c (k+1) :=
  either (either (.var (.tag t (.inl 0))) (.var (.tag t (.inl 1))))
    (either (.var (.tag t (.inl 2))) (.var (.tag t (.inl 3))))

def second : Gate p w u c (k+1) := .var (.tag 1 (.inl 3))

def const (l : ℕ) (f : Effect p w u) (j : Channel p w u b) : Gate p w u c (k+1) :=
  .bit (signal l f j)

variable (d : Public p u c) (r : Cursors p w u) (s : Store p u c)
    (a : Option (Cipher p)) (l : ℕ) (A : Pass) (j : Channel p w u b)

theorem tail : s.log[1]? = s.log.tail.head? := by
  cases s.log with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

theorem head : s.log[0]? = s.log.head? := by cases s.log <;> rfl

theorem found_ok (t : Fin (2*(k+1)+2)) :
    (found t).eval (live d r s) = s.log[t.val]?.isSome := by
  simp only [found,either,Expr.eval,live]
  rcases s.log[t.val]? with (_|((_|_)|_|_)) <;> rfl

def accept : ℕ → Gate p w u c (k+1)
  | 0 => if A = .boot then Mux (found 0) (liftOut (rawField a true l) j)
      (const l (.inl none) j) else const l (.inl none) j
  | 1 => Mux (tag 2)
      (if A = .pre 0 then const l (.inl (some .requestPre)) j
        else if A = .post 0 then liftOut (rawField a false l) j else const l (.inl none) j)
      (const l (.inl none) j)
  | 2 => Mux (both (tag 2) (found 1))
      (const l (Pulse.ordinary (Control.Structural.advance A) .saveReply) j)
      (const l (.inl none) j)
  | 3 => if Control.Structural.advance A = .boot then Mux (both (tag 2) second)
      (liftOut rawReply j) (const l (.inl none) j) else const l (.inl none) j
  | t+4 => const l (.inr (Control.Structural.advance A,t,2)) j

theorem tag_ok (i : Fin 4) :
    (tag (w:=w) (u:=u) (c:=c) (k:=k) i).eval (live d r s) = tagBit s.log.head? (.inl i) := by
  change tagBit s.log[0]? (.inl i) = _
  rw [head]

theorem second_ok :
    (second (k:=k)).eval (live d r s) = tagBit s.log.tail.head? (.inl 3) := by
  change tagBit s.log[1]? (.inl 3) = _
  rw [tail]

theorem accept_ok (i : ℕ) :
    (accept (k:=k) a l A j i).eval (live d r s) =
      signal l (Pulse.request A r.user (a.getD (ciphertext r.latch))
        (s.log.head?,s.log.tail.head?) i) j := by
  match i with
  | 0 =>
    rw [accept,Pulse.request]
    by_cases boot : A = .boot
    · rw [ite_eq_left boot,mux_eval,found_ok]
      change (if s.log[0]?.isSome then _ else _) = _
      rw [head]
      cases s.log.head? with
      | none => rfl
      | some x =>
        simp only [Option.isSome_some,ite_true,Pulse.ordinary,boot]
        exact lift_ok d r s _ _ (rawSel_ok d r s a l) j
    · cases s.log.head? <;> simp only [boot,ite_false,Option.isSome_some,ite_true,
        Pulse.ordinary] <;> rfl
  | 1 =>
    rw [accept,mux_eval,tag_ok,Pulse.request]
    rcases hx : s.log.head? with _|((_|_)|x|v)
    all_goals try rfl
    have z := lift_ok d r s (k:=k) _ _ (rawRes_ok d r s a l x hx) j
    cases A with
    | pre i | post i =>
      cases i <;> simp [tagBit] <;> first | rfl | exact z
    | _ => simp [tagBit]; rfl
  | 2 =>
    rw [accept,mux_eval,both,Expr.eval,tag_ok,found_ok]
    change (if (_ && s.log[1]?.isSome) then _ else _) = _
    rw [tail,Pulse.request]
    rcases s.log.head? with _|((_|_)|x|v) <;> cases s.log.tail.head? <;> rfl
  | 3 =>
    rw [accept,Pulse.request]
    by_cases boot : Control.Structural.advance A = .boot
    · rw [ite_eq_left boot,mux_eval,both,Expr.eval,tag_ok,second_ok]
      rcases s.log.head? with _|((_|_)|x|v)
      all_goals try rfl
      rcases hx : s.log.tail.head? with _|((_|_)|y|r')
      all_goals try rfl
      simp only [Pulse.ordinary,boot,ite_true]
      exact lift_ok d r s _ _ (rawReply_ok d r s r' hx) j
    · rw [ite_eq_right boot]
      rcases s.log.head? with _|(_|_|_) <;> rcases s.log.tail.head? with _|(_|_|_) <;>
        simp only [Pulse.ordinary,ite_eq_right boot] <;> rfl
  | t+4 => rfl

def requestGate (i : ℕ) : Gate p w u c (k+1) :=
  Mux (deniedGate d a) (const l (.inr (A,i,0)) j) (accept a l A j i)

theorem request_ok (hs : supplied d s) (i : ℕ) :
    (requestGate (k:=k) d a l A j i).eval (live d r s) =
      signal l (Pulse.route A i (s.log.head?,s.log.tail.head?)
        (hits s.issued r.user (a.getD (ciphertext r.latch)))
        (.submit r.user (a.getD (ciphertext r.latch)))) j := by
  rw [requestGate,mux_eval,denied_ok d r s hs,accept_ok,Pulse.route]
  split <;> rfl

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
