import ReaderNextClock
import ReaderGuardKey

/-! Finite instruction templates for a single pulse. The growing operands
are projected from the cursor only when computing the instruction number. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open Source.Adaptive.Readout
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w u : ℕ}

inductive Symbol (p : Profile)
  | x | cx | ccx | had | t | tdg
  | read (v : Source.Frame p)
  | swap (a b : Source.Frame p)
  | expand | launch | digest | lanePre | lanePost | observe
  | select (ct : Source.Cipher p)
  | requestPre
  | response (ct : Source.Cipher p) (x : Option (Derive p))
  | saveReply
  | restore (r : Field p)

namespace Symbol

def code (s : Source.Cursors p w u) : Symbol p → Pulse.Code p w u
  | .x => .gate (.x s.target)
  | .cx => .gate (.cx s.left s.target)
  | .ccx => .gate (.ccx s.left s.right s.target)
  | .had => .gate (.had s.target)
  | .t => .gate (.t s.target)
  | .tdg => .gate (.tdg s.target)
  | .read v => .gate (.read v s.target)
  | .swap a b => .gate (.swap a b s.target)
  | .expand => .expand
  | .launch => .launch
  | .digest => .digest
  | .lanePre => .lanePre
  | .lanePost => .lanePost
  | .observe => .observe s.target
  | .select ct => .select s.user ct
  | .requestPre => .requestPre
  | .response ct z₀ => .response s.user ct z₀
  | .saveReply => .saveReply
  | .restore r => .restore r

def advanceBy : Symbol p → Option ℕ
  | .observe | .select _ => some 0
  | .saveReply => some 1
  | _ => none

def place (z : Symbol p) (r : ℕ) := ((z.advanceBy).map (fun k => r+k)).getD 0

theorem place_eq (z : Symbol p) (s : Source.Cursors p w u) (r : ℕ) :
    place z r = (code s z).position r := by cases z <;> rfl

open Offset (literal arg)

/-- The offset follows the right-associated sums and dependent pairs of
`Radix.code`. The optional derive operand has the zero slot for none. -/
def offset (z : Symbol p) : Offset :=
  let m := arg .span
  let j := arg .user
  let t := arg .target
  let l := arg .left
  let r := arg .right
  let h := literal (Fintype.card (Source.Frame p))
  let c := literal (Fintype.card (Source.Cipher p))
  let a := literal (Fintype.card (Derive p) + 1)
  let lit {T : Type} [Fintype T] (v : T) := literal ((Fintype.equivFin T v).val)
  let afterXor := fun o : Offset => m + (m*m + o)
  let afterToffoli := fun o : Offset => afterXor (m*(m*m) + o)
  let afterPhase := fun o : Offset => afterToffoli (m + (m + (m + o)))
  let afterLocal := fun o : Offset => afterPhase (h*m + h*(h*m)) + o
  let afterProbes := fun o : Offset => afterLocal (1 + (1 + (1 + (1 + (1 + o)))))
  let afterSelect := fun o : Offset => afterProbes (m + (arg .users*c + o))
  let afterResponse := fun o : Offset => afterSelect (1 + (arg .users*(c*a) + o))
  match z with
  | .x => t
  | .cx => m + (t + m*l)
  | .ccx => afterXor (t + m*r + (m*m)*l)
  | .had => afterToffoli t
  | .t => afterToffoli (m + t)
  | .tdg => afterToffoli (m + (m + t))
  | .read v => afterPhase (t + m*lit v)
  | .swap v y => afterPhase (h*m + (t + m*lit y + (h*m)*lit v))
  | .expand => afterLocal 0
  | .launch => afterLocal (1+0)
  | .digest => afterLocal (1+(1+0))
  | .lanePre => afterLocal (1+(1+(1+0)))
  | .lanePost => afterLocal (1+(1+(1+(1+0))))
  | .observe => afterProbes t
  | .select ct => afterProbes (m + (lit ct + c*j))
  | .requestPre => afterSelect 0
  | .response ct z₀ =>
      let d : Radix (Derive p) := ⟨_,(Fintype.equivFin (Derive p)).symm⟩
      afterSelect (1 + (literal ((d.optional.read.symm z₀).val) + a*lit ct + (c*a)*j))
  | .saveReply => afterResponse 0
  | .restore v => afterResponse (1 + lit v)

theorem offset_eq (z : Symbol p) (s : Source.Cursors p w u) :
    z.offset.eval (args (w+1) u s.target.val s.left.val s.right.val s.user.val) + 1 =
      (Radix.code p w u).number (some (code s z)) := by
  cases z <;> rfl

end Symbol
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard.Next
