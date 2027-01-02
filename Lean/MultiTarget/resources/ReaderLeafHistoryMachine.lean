import ReaderLeafHistory

/-! All record addresses, including ladder controls and row strides,
are unary tape computations. Neither the number of history rows nor
the record width is stored in finite control. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
variable {T : Type} [Fintype T] (op : Ops T) {zero : T}
    {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits} {d : ℕ}
    {m e r s t i : ∀ n, X n → List ℕ → ℕ} {b : ∀ n, X n → List ℕ → Bool}
    {y : ∀ n, X n → List ℕ → ℕ → Bool}

def controlReader (en : Counter input d e) (tmp : Counter input d s) (j : Counter input d i) :
    Counter input d (fun n x z => control (e n x z) (s n x z) (i n x z)) :=
  ((Read.lt (Counter.const 0) j).chooseCounter
    (tmp.add (j.sub (Counter.const 1))) en).congr (by intros; simp only [control,decide_eq_true_eq])

def stepReader (en : Counter input d e) (row : Counter input d r) (tmp : Counter input d s)
    (j : Counter input d i) (bit : Read input d b) :
    Indexed input d zero (fun n x z => step op (e n x z) (r n x z) (s n x z) (i n x z) (b n x z)) :=
  let c := controlReader en tmp j
  (Indexed.single c (row.add j) (tmp.add j) (Read.const op.ccx)).append
    (Indexed.choose bit Indexed.nil
      (Indexed.single c (tmp.add j) (Counter.const 0) (Read.const op.cx)))

abbrev BitsAt (input : ∀ n, X n → Streaming.Box.Bits) (d : ℕ)
    (y : ∀ n, X n → List ℕ → ℕ → Bool) :=
  Read input (d+2) (fun n x z => y n x z.tail.tail (atReg 1 z))

def ladderReader (len : Counter input d m) (en : Counter input d e)
    (row : Counter input d r) (tmp : Counter input d s) (target : Counter input d t)
    (bit : BitsAt input d y) :
    Indexed input d zero (fun n x z =>
      ladderList op (m n x z) (e n x z) (r n x z) (s n x z) (t n x z) (y n x z)) := by
  let g := stepReader (zero:=zero) op en.weaken.weaken row.weaken.weaken tmp.weaken.weaken
    (Counter.reg ⟨1,by omega⟩) bit
  let h := Indexed.single (zero:=zero) (controlReader en tmp len) target (Counter.const 0)
    (Read.const op.cx)
  exact ((Indexed.loop len g).append h).append (Indexed.loop len g.reverse).reverse

def testReader (len : Counter input d m) (row : Counter input d r) (tmp : Counter input d s)
    (bit : BitsAt input d y) :
    Indexed input d zero (fun n x z => test op (m n x z) (r n x z) (s n x z) (y n x z)) :=
  let en := tmp.add len
  let h := Indexed.single (zero:=zero) en (Counter.const 0) (Counter.const 0) (Read.const op.x)
  (h.append (ladderReader op len en row tmp (tmp.add (len.add (Counter.const 1))) bit)).append h

def fanReader (len : Counter input d m) (row : Counter input d r) (tmp : Counter input d s)
    (bit : BitsAt input d y) :
    Indexed input d zero (fun n x z => fanList op (m n x z) (r n x z) (s n x z) (y n x z)) :=
  let drive := tmp.add (len.add (Counter.const 2))
  let cell := row.weaken.weaken.add (Counter.reg ⟨1,by omega⟩)
  Indexed.loop len (Indexed.choose bit
    (Indexed.single drive.weaken.weaken cell (Counter.const 0) (Read.const op.cx)) Indexed.nil)

def exchangeReader (len : Counter input d m) (row : Counter input d r) (tmp : Counter input d s)
    (target : Counter input d t) (bit : BitsAt input d y) :
    Indexed input d zero (fun n x z => exchange op (m n x z) (r n x z) (s n x z)
      (t n x z) (y n x z)) :=
  let a := testReader (zero:=zero) (y:=fun _ _ _ _ => false) op len row tmp (Read.const false)
  let v := a.append (testReader op len row tmp bit)
  let drive := tmp.add (len.add (Counter.const 2))
  let flag := tmp.add (len.add (Counter.const 1))
  let c := Indexed.single (zero:=zero) target flag drive (Read.const op.ccx)
  let h := Indexed.single (zero:=zero) drive drive (Counter.const 0) (Read.const op.cx)
  ((((v.append c).append h).append (fanReader op len row tmp bit)).append c).append v

def program (a r s t : ℕ) (y : Bool → ℕ → Bool) :=
  exchange op a r s t (y true) ++ [(t,0,0,op.x)] ++
    exchange op a r s t (y false) ++ [(t,0,0,op.x)]

def reader {ys : ∀ n, X n → List ℕ → Bool → ℕ → Bool}
    (len : Counter input d m) (row : Counter input d r) (tmp : Counter input d s)
    (target : Counter input d t) (bit : ∀ b, BitsAt input d (fun n x z => ys n x z b)) :
    Indexed input d zero (fun n x z => program op (m n x z) (r n x z) (s n x z)
      (t n x z) (ys n x z)) :=
  let a := Indexed.single (zero:=zero) target (Counter.const 0) (Counter.const 0) (Read.const op.x)
  let g := fun b => exchangeReader (zero:=zero) (y:=fun n x z => ys n x z b)
    op len row tmp target (bit b)
  (((g true).append a).append (g false)).append a

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf.History
