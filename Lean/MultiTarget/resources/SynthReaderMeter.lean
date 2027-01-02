import SynthReaderCatalog

/-! Run every gate projection with the actual register file, including
the gate index and row address. The machine computes addresses and scans
the program image on the input tape. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

namespace Directory
variable {γ : Type} [Fintype γ] {m t g : ℕ}

def literal : Script raw 4 (fun _ tape r => fetch tape (atReg 2 r.tail)
    (loc (atReg 1 r.tail) (atReg 0 r.tail) (atReg 0 r) 4)) :=
  sliceAt (Counter.reg (d := 3) 2).weaken (position 4)

def room (m t g : ℕ) := 2*(m+t+t+g)+4

def price (zero : γ) (n m t g : ℕ) :=
  let R := room m t g
  let a := indexed zero
  a.count.time n R + (a.number .a).time n R + (a.number .b).time n R +
    (a.number .c).time n R + a.tagAt.time n R + literal.time n R

theorem price_poly (zero : γ) {M T G : ℕ → ℕ} (hm : Poly M) (ht : Poly T) (hg : Poly G) :
    Poly fun n => price zero n (M n) (T n) (G n) := by
  have hr : Poly fun n => room (M n) (T n) (G n) :=
    ((Poly.const 2).mul (((hm.add ht).add ht).add hg)).add (Poly.const 4)
  let a := indexed zero
  exact (((((a.count.poly hr).add ((a.number .a).poly hr)).add ((a.number .b).poly hr)).add
    ((a.number .c).poly hr)).add (a.tagAt.poly hr)).add (literal.poly hr)

namespace Catalog
variable (a : Catalog γ m t g)

theorem count_ok (zero : γ) (n : ℕ) (i : Fin m) :
    let input := Routine.home n a.tape
    let r := store [i.val,t,g] []
    let count := (indexed zero).count
    (count.program (α:=Bool)).OK input (Box.home [] r) () input
      (Box.frame [] (Box.marks (a.rows i).length) r) [] (count.time n (room m t g)) := by
  intro input r k
  have h := (k.correct (α:=Bool) n a.tape [i.val,t,g] [] (room m t g) rfl
    (by simp only [store_cons,store_nil,List.length_append,List.length_nil,
      Box.plen,Box.marks_len,room]; omega)).2
  have e : (listing zero a.tape g t i.val).length = (a.rows i).length := by
    rw [a.listing_exact,List.length_map]
  rw [← e]
  exact h

theorem read_ok (zero : γ) (n : ℕ) (i : Fin m) (j : Fin (a.rows i).length) :
    let input := Routine.home n a.tape
    let r := store [j.val,i.val,t,g] []
    let k := indexed zero
    let R := room m t g
    let x := (a.rows i)[j.val]
    (∀ part, ((k.number part).program (α:=Bool)).OK input (Box.home [] r) () input
      (Box.frame [] (Box.marks (part.project x.1)) r) [] ((k.number part).time n R)) ∧
    (k.tagAt.program (α:=Bool)).OK input (Box.home [] r) x.1.2.2.2 input (Box.home [] r)
      [] (k.tagAt.time n R) ∧
    literal.program.OK input (Box.home [] r) () input (Box.home [] r) x.2 (literal.time n R) := by
  intro input r k R x
  have hj := a.length i
  have hr : r.length ≤ R := by
    simp only [r,store_cons,store_nil,List.length_append,List.length_nil,Box.plen,Box.marks_len,R,room]
    omega
  have e : k.atPos n a.tape [j.val,i.val,t,g] = x.1 := by
    rw [a.atPos zero,List.getElem?_map,List.getElem?_eq_getElem j.isLt]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro part
    rw [← e]
    exact ((k.number part).correct (α:=Bool) n a.tape _ [] R rfl hr).2
  · rw [← e]
    exact k.tagAt.correct (α:=Bool) n a.tape _ [] R rfl hr
  · rw [show x.2 = _ from (a.literal_at i j).symm]
    exact literal.correct n a.tape [j.val,i.val,t,g] [] R rfl hr

end Catalog

end Directory

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
