import ReaderLeafDecode
import Mathlib.Tactic.DeriveFintype

/-! Decode the local instruction nested inside the gate constructor.
The three unbounded operands remain separate from the finite frame. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Radix
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

inductive Form (H : Type)
  | idle | flip | cx | ccx | had | t | tdg
  | read (v : H)
  | swap (v z : H)
  deriving Fintype

structure Parts (H : Type) (w : ℕ) where
  tag : Form H
  a : Fin (w+1)
  b : Fin (w+1)
  c : Fin (w+1)

abbrev LocalData (H : Type) (n : ℕ) :=
  Fin n ⊕ (Σ _ : Fin n, Fin n) ⊕ (Σ _ : Fin n, Σ _ : Fin n, Fin n) ⊕
  Fin n ⊕ Fin n ⊕ Fin n ⊕ (Σ _ : H, Fin n) ⊕ (Σ _ : H, Σ _ : H, Fin n)

variable {H : Type} {w : ℕ}

def parts : Option (LocalData H (w+1)) → Parts H w
  | none => ⟨.idle,0,0,0⟩
  | some (.inl i) => ⟨.flip,i,0,0⟩
  | some (.inr (.inl t)) => ⟨.cx,t.1,t.2,0⟩
  | some (.inr (.inr (.inl t))) => ⟨.ccx,t.1,t.2.1,t.2.2⟩
  | some (.inr (.inr (.inr (.inl i)))) => ⟨.had,i,0,0⟩
  | some (.inr (.inr (.inr (.inr (.inl i))))) => ⟨.t,i,0,0⟩
  | some (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => ⟨.tdg,i,0,0⟩
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inl t))))))) => ⟨.read t.1,t.2,0,0⟩
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inr t))))))) => ⟨.swap t.1 t.2.1,t.2.2,0,0⟩

local infixr:50 " <+> " => Radix.sum
local infixr:60 " <×> " => Radix.operands

def localBook (h : Radix H) (n : ℕ) : Radix (LocalData H n) :=
  let i := fin n
  i <+> i <×> i <+> i <×> i <×> i <+> i <+> i <+> i <+> h <×> i <+> h <×> h <×> i

def form (v : Bool × Bool × Bool × Bool × Bool × Bool × Option H × Option H × Option H) :
    Form H :=
  let (x,b,c,h,t,d,r,u,w) := v
  if x then .flip else if b then .cx else if c then .ccx else if h then .had else
  if t then .t else if d then .tdg else
  match r,u,w with
  | some v,_,_ => .read v
  | _,some a,some b => .swap a b
  | _,_,_ => .idle

variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    [Fintype H] {W : ℕ → ℕ}

structure LocalReaders (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ)
    (v : ∀ n, X n → List ℕ → Parts H (W n)) where
  tag : Read input d (fun n x r => (v n x r).tag)
  a : Counter input d (fun n x r => (v n x r).a.val)
  b : Counter input d (fun n x r => (v n x r).b.val)
  c : Counter input d (fun n x r => (v n x r).c.val)

def parseLocal (h : Radix H) {v : ∀ n, X n → List ℕ → Option (LocalData H (W n+1))}
    (z : Digit input d (fun n => localBook h (W n+1)) v)
    (m : Counter input d (fun n _ _ => W n+1)) :
    LocalReaders input d (fun n x r => parts (v n x r)) := by
  let f := Counter.const (input:=input) (d:=d) h.size
  let x := z.left m
  let b := z.right m
  let cx := (b.left (m.mul m)).unpack
  let c := b.right (m.mul m)
  let ccx := (c.left (m.mul (m.mul m))).unpack
  let tail := (ccx.second m (m.mul m)).unpack
  let y := c.right (m.mul (m.mul m))
  let t := y.right m
  let i := t.right m
  let r := i.right m
  let rd := (r.left (f.mul m)).unpack
  let sw := (r.right (f.mul m)).unpack
  let sw2 := (sw.second f (f.mul m)).unpack
  let tag := x.present.pair <| cx.present.pair <| ccx.present.pair <| (y.left m).present.pair <|
    (t.left m).present.pair <| (i.left m).present.pair <|
    (Digit.finite h (rd.first f m)).pair <| (Digit.finite h (sw.first f (f.mul m))).pair
      (Digit.finite h (sw2.first f m))
  let a := ((((((x.value.add (cx.first m m).value).add (ccx.first m (m.mul m)).value).add
    (y.left m).value).add (t.left m).value).add (i.left m).value).add
    (rd.second f m).value).add (sw2.second f m).value
  let b₂ := (cx.second m m).value.add (tail.first m m).value
  refine ⟨(tag.map form).congr ?_,a.congr ?_,b₂.congr ?_,(tail.second m m).value.congr ?_⟩
  all_goals
    intro n x r _
    rcases v n x r with _ | (_|_|_|_|_|_|_|_) <;> simp [parts,form]

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
