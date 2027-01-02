import CoherentReplayRequest

/-! Resolve each local gate from three one-hot cursors. Read and swap
literals come from the current source opcode. The transmitter never
iterates over the values of an address, frame or measurement register. -/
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

abbrev Triple (w : ℕ) := Fin (w+1) × Fin (w+1) × Fin (w+1)

def matchesAt (y : Triple w) : Gate p w u c (k+1) :=
  .lut (fun a b c => a && b && c) (.var (.reg (.target y.1))) (.var (.reg (.left y.2.1)))
    (.var (.reg (.right y.2.2)))

def chooseAt (f : Triple w → Bool) : Gate p w u c (k+1) :=
  anyOf (fun y => both (matchesAt y) (.bit (f y)))

def localAt (op : Opcode p) (y : Triple w) : Command p w u :=
  match op with
  | .x | .load _ => .gate (.x y.1)
  | .cx => .gate (.cx y.2.1 y.1)
  | .ccx => .gate (.ccx y.2.1 y.2.2 y.1)
  | .had => .gate (.had y.1)
  | .t => .gate (.t y.1)
  | .tdg => .gate (.tdg y.1)
  | .read v => .gate (.read v y.1)
  | .swap v v' => .gate (.swap v v' y.1)
  | .expand => .expand
  | .transform => .transform
  | _ => .idle

variable (d : Public p u c) (r : Cursors p w u) (s : Store p u c)
    (l : ℕ) (A : Pass) (j : Channel p w u b) (i : ℕ)

theorem choose_ok (f : Triple w → Bool) :
    (chooseAt (k:=k) f).eval (live d r s) = f (r.target,r.left,r.right) := by
  apply Bool.eq_iff_iff.mpr
  rw [chooseAt,any_eval]
  simp only [both,matchesAt,Expr.eval,live,bits, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨⟨e,h⟩,k⟩,v⟩
    dsimp only at e h k
    subst a b c
    exact v
  · exact fun h => ⟨_,⟨⟨rfl,rfl⟩,rfl⟩,h⟩

def regular (op : Opcode p) : Gate p w u c (k+1) :=
  chooseAt fun y => signal l (Pulse.route A i (none,none) false (localAt op y)) j

def watch : Gate p w u c (k+1) :=
  match i with
  | 0 => Mux (found 0)
      (chooseAt fun y => signal l (Pulse.ordinary A (.observe y.1)) j) (const l (.inl none) j)
  | t+1 => const l (.inr (A,t,1)) j

theorem watch_ok :
    (watch (k:=k) l A j i).eval (live d r s) =
    signal l (Pulse.route A i (s.log.head?,s.log.tail.head?) false (.observe r.target)) j := by
  cases i with
  | zero =>
    rw [watch,mux_eval,found_ok,choose_ok,Pulse.route]
    change (if s.log[0]?.isSome then _ else _) = _
    rw [head];split <;> rfl
  | succ i => rfl

def routeBit (op : Opcode p) : Gate p w u c (k+1) :=
  Mux (.var (.reg .skip)) (const l (.inr (A,i,0)) j)
    (match op with
    | .observe => watch l A j i
    | .decap ct => requestGate d (some ct) l A j i
    | .submit => requestGate d none l A j i
    | .load x => Mux (.var (.reg (.reply x))) (regular l A j i op) (const l (.inr (A,i,0)) j)
    | _ => regular l A j i op)

theorem route_ok (hs : supplied d s) (op : Opcode p) :
    (routeBit (k:=k) d l A j i op).eval (live d r s) = signal l (effect op r s A i) j := by
  unfold routeBit effect dispatch
  rw [mux_eval]
  change (if r.skip then _ else _) = _
  cases h : r.skip
  · cases op with
    | observe => exact watch_ok d r s l A j i
    | decap ct => exact request_ok d r s (some ct) l A j hs i
    | submit => exact request_ok d r s none l A j hs i
    | load x =>
      simp only [Bool.false_eq_true,ite_false,mux_eval,regular,choose_ok]
      change (if r.reply x then _ else _) = _
      cases r.reply x <;> rfl
    | expand | x | cx | ccx | had | t | tdg | read | swap =>
      simp only [Bool.false_eq_true,ite_false,regular,choose_ok]
      cases i <;> rfl
    | transform =>
      simp only [Bool.false_eq_true,ite_false,regular,choose_ok]
      match i with
      | 0 | 1 | 2 | _+3 => rfl
    | _ => simp only [Bool.false_eq_true,ite_false,regular,choose_ok]; rfl
  · rfl

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed.Tick
