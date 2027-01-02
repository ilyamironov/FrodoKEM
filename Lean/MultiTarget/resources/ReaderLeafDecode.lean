import ReaderLeafDigits

/-! A uniform decoder for all twelve alternatives in the code radix.
The static table selector reads only finite operands. The unbounded
local instruction, measurement offset, and user indices stay on tape. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Radix
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

abbrev Raw (A C D R : Type) (w u : ℕ) :=
  A ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin w ⊕
  (Σ _ : Fin u, C) ⊕ Unit ⊕ (Σ _ : Fin u, Σ _ : C, Option D) ⊕ Unit ⊕ R

abbrev Flags (C D R : Type) :=
  Bool × Bool × Bool × Bool × Bool × Bool × Option (Σ _ : C, Option D) × Option R

section
local infixr:50 " <+> " => Radix.sum
local infixr:60 " <×> " => Radix.operands
variable {A C D R : Type} {w u : ℕ}

def layout (a : Radix A) (c : Radix C) (d : Radix D) (r : Radix R) (w u : ℕ) :
    Radix (Raw A C D R w u) :=
  a <+> unit <+> unit <+> unit <+> unit <+> unit <+> fin w <+>
    fin u <×> c <+> unit <+> fin u <×> c <×> optional d <+> unit <+> r

def lo {A B : Type} (v : Option (A ⊕ B)) := v.bind Sum.getLeft?
def hi {A B : Type} (v : Option (A ⊕ B)) := v.bind Sum.getRight?

def obs (v : Option (Raw A C D R w u)) := lo (hi (hi (hi (hi (hi (hi v))))))
def selectOp (v : Option (Raw A C D R w u)) := lo (hi (hi (hi (hi (hi (hi (hi v)))))))
def responseOp (v : Option (Raw A C D R w u)) :=
  lo (hi (hi (hi (hi (hi (hi (hi (hi (hi v)))))))))
def saveOp (v : Option (Raw A C D R w u)) :=
  lo (hi (hi (hi (hi (hi (hi (hi (hi (hi (hi v))))))))))
def restoreOp (v : Option (Raw A C D R w u)) :=
  hi (hi (hi (hi (hi (hi (hi (hi (hi (hi (hi v))))))))))

def flags (v : Option (Raw A C D R w u)) : Flags C D R :=
  (v.isSome,(lo (hi v)).isSome,(lo (hi (hi v))).isSome,(lo (hi (hi (hi v)))).isSome,
    (lo (hi (hi (hi (hi v))))).isSome,(lo (hi (hi (hi (hi (hi v)))))).isSome,
    (responseOp v).map Sigma.snd,restoreOp v)

def user (v : Option (Raw A C D R w u)) :=
  ((responseOp v).map (fun z => z.1.val)).getD 0

def selUser (v : Option (Raw A C D R w u)) :=
  ((selectOp v).map (fun z => z.1.val)).getD 0

end

variable {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    {A : ℕ → Type} {C D R : Type} [Fintype C] [Fintype D] [Fintype R] {W U : ℕ → ℕ}

structure Decoded (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ) (a : ∀ n, Radix (A n))
    (v : ∀ n, X n → List ℕ → Option (Raw (A n) C D R (W n) (U n))) where
  gate : Digit input d a (fun n x r => lo (v n x r))
  observe : Digit input d (fun n => fin (W n)) (fun n x r => obs (v n x r))
  select : Read input d (fun n x r => (selectOp (v n x r)).map Sigma.snd)
  selected : Counter input d (fun n x r => selUser (v n x r))
  save : Read input d (fun n x r => (saveOp (v n x r)).isSome)
  owner : Counter input d (fun n x r => user (v n x r))
  table : Read input d (fun n x r => flags (v n x r))

def parse (a : ∀ n, Radix (A n)) (c : Radix C) (der : Radix D) (field : Radix R)
    {v : ∀ n, X n → List ℕ → Option (Raw (A n) C D R (W n) (U n))}
    (z : Digit input d (fun n => layout (a n) c der field (W n) (U n)) v)
    (count : Counter input d (fun n _ _ => (a n).size))
    (width : Counter input d (fun n _ _ => W n))
    (users : Counter input d (fun n _ _ => U n)) : Decoded input d a v := by
  let one := Counter.const (input:=input) (d:=d) 1
  let e := z.right count
  let l := e.right one
  let d₀ := l.right one
  let p := d₀.right one
  let t := p.right one
  let i := t.right one
  let s := i.right width
  let m := Counter.const (input:=input) (d:=d) c.size
  let sel := (s.left (users.mul m)).unpack
  let k := s.right (users.mul m)
  let y := k.right one
  let data := operands c (optional der)
  let len := Counter.const (input:=input) (d:=d) data.size
  let response := (y.left (users.mul len)).unpack
  let save := y.right (users.mul len)
  let restore := save.right one
  let reply := Digit.finite data (response.second users len)
  let tag := z.present.pair <| (e.left one).present.pair <| (l.left one).present.pair <|
    (d₀.left one).present.pair <| (p.left one).present.pair <| (t.left one).present.pair <|
    reply.pair (Digit.finite field restore)
  refine ⟨z.left count,i.left width,?_,?_,(save.left one).present,?_,?_⟩
  · exact (Digit.finite c (sel.second users m)).congr (by
      intro n x r _
      simp only [selectOp,hi,lo,Option.map_map,Function.comp_def])
  · exact (sel.first users m).value.congr (by
      intro n x r _
      simp only [selUser,selectOp,hi,lo,Option.map_map,Function.comp_def])
  · exact (response.first users len).value.congr (by
      intro n x r _
      simp only [user,responseOp,hi,lo,Option.map_map,Function.comp_def])
  · exact tag.congr (by
      intro n x r _
      simp only [flags,responseOp,restoreOp,hi,lo,Option.map_map,Function.comp_def])

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
