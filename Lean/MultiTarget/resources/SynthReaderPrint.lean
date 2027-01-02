import SynthReaderMeter

/-!
Turn indexed instructions into a binary boot block. Six template words
(reset, the three cursor increments, boot and tail) occupy row zero. They are
read from the image just like the operands. Control does not grow with
the profile, the number of gates or the board width.
-/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

namespace Directory
variable {γ : Type} [Fintype γ] {m t g : ℕ}

open Gen (copies)

def template (x : List Bool) (g t k : ℕ) := fetch x g (loc t 0 k 4)

def cursor (h : ℕ → List Bool) (x : Instruction γ) :=
  h 0 ++ (copies x.1 (h 1) ++ copies x.2.1 (h 2) ++ copies x.2.2.1 (h 3))

def spell (move : γ → Bool) (h : ℕ → List Bool) (x : Instruction γ) (tok : List Bool) :=
  (if move x.2.2.2 then cursor h x else []) ++ tok ++ h 0

def output (zero : γ) (move : γ → Bool) (x : List Bool) (g t i : ℕ) :=
  let h := template x g t
  let xs := listing zero x g t i
  h 4 ++ (List.ofFn fun j : Fin xs.length =>
    spell move h ((xs[j.val]?).getD (0,0,0,zero)) (fetch x g (loc t i j.val 4))).flatten ++ (h 0 ++ h 5 ++ h 0)

variable {d : ℕ} {u v s : ∀ _ : ℕ, List Bool → List ℕ → ℕ}

def fixedWord (gates : Counter raw d u) (size : Counter raw d v) (k : ℕ) :
    Script raw d (fun n x r => template x (v n x r) (u n x r) k) :=
  let b := (((Counter.const 5).mul gates).add (Counter.const 1)).mul (Counter.const 0)
  sliceAt size ((Counter.const (5*k+4+1)).add b)

def repeatWord (gates : Counter raw d u) (size : Counter raw d v) (k : ℕ)
    (times : Counter raw d s) :
    Script raw d (fun n x r => copies (s n x r) (template x (v n x r) (u n x r) k)) :=
  (Script.each times (g := fun n x r _ => template x (v n x r) (u n x r) k)
    (fixedWord gates.weaken.weaken size.weaken.weaken k) (by intros; rfl)).congr
      (by intros; rw [List.ofFn_const]; rfl)

variable (zero : γ) (move : γ → Bool)

def pad : Script raw 5 (fun n x r =>
    cursor (template x (atReg 2 r.tail.tail) (atReg 1 r.tail.tail))
      ((indexed zero).atPos n x r.tail)) :=
  let u := (Counter.reg (d := 3) (input := raw) 1).weaken.weaken
  let v := (Counter.reg (d := 3) (input := raw) 2).weaken.weaken
  let idx := indexed zero
  (fixedWord u v 0).append (((repeatWord u v 1 (idx.number .a).weaken).append
    (repeatWord u v 2 (idx.number .b).weaken)).append (repeatWord u v 3 (idx.number .c).weaken))

def maybePad : Script raw 5 (fun n x r =>
    if move ((indexed zero).atPos n x r.tail).2.2.2 then
      cursor (template x (atReg 2 r.tail.tail) (atReg 1 r.tail.tail)) ((indexed zero).atPos n x r.tail)
    else []) :=
  ((indexed zero).tagAt.weaken.map move).branch (body := fun b n x r =>
    if b then cursor (template x (atReg 2 r.tail.tail) (atReg 1 r.tail.tail))
      ((indexed zero).atPos n x r.tail) else [])
    (by intro b; cases b; exact Script.fixed []; exact pad zero)

def gate : Script raw 5 (fun n x r =>
    spell move (template x (atReg 2 r.tail.tail) (atReg 1 r.tail.tail))
      ((indexed zero).atPos n x r.tail) (fetch x (atReg 2 r.tail.tail)
        (loc (atReg 1 r.tail.tail) (atReg 0 r.tail.tail) (atReg 0 r.tail) 4))) :=
  let u := (Counter.reg (d := 3) (input := raw) 1).weaken.weaken
  let v := (Counter.reg (d := 3) (input := raw) 2).weaken.weaken
  ((maybePad zero move).append (sliceAt v (position 4).weaken)).append (fixedWord u v 0)

def run : Script raw 3 (fun _ x r => output zero move x (atReg 2 r) (atReg 1 r) (atReg 0 r)) :=
  let u := Counter.reg (input := raw) (d := 3) 1
  let v := Counter.reg (input := raw) (d := 3) 2
  let ins := Script.each (indexed zero).count
    (g := fun n x r j => spell move (template x (atReg 2 r) (atReg 1 r))
      ((indexed zero).atPos n x (j::r)) (fetch x (atReg 2 r) (loc (atReg 1 r) (atReg 0 r) j 4)))
    (gate zero move) (by intros; rfl)
  ((fixedWord u v 4).append ins).append
    (((fixedWord u v 0).append (fixedWord u v 5)).append (fixedWord u v 0))

def clock (n m t g : ℕ) := (run zero move).time n (room m t g)

theorem clock_poly {M T G : ℕ → ℕ} (hm : Poly M) (ht : Poly T) (hg : Poly G) :
    Poly fun n => clock zero move n (M n) (T n) (G n) :=
  (run zero move).poly (((Poly.const 2).mul (((hm.add ht).add ht).add hg)).add (Poly.const 4))

namespace Catalog
variable (a : Catalog γ m t g)

theorem output_eq (i : Fin m) :
    let h := template a.tape g t
    output zero move a.tape g t i.val =
      h 4 ++ ((a.rows i).flatMap fun e => spell move h e.1 e.2) ++ (h 0 ++ h 5 ++ h 0) := by
  intro h
  unfold output
  dsimp only
  rw [a.listing_exact]
  apply congrArg (· ++ (h 0 ++ h 5 ++ h 0))
  apply congrArg (h 4 ++ ·)
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro j hj _
  have hj' : j < (a.rows i).length := by simpa using hj
  rw [List.getElem_ofFn, List.getElem_map, List.getElem?_map, List.getElem?_eq_getElem hj']
  have e : fetch a.tape g (loc t i.val j 4) = ((a.rows i)[j]).2 := a.literal_at i ⟨j,hj'⟩
  rw [e]
  rfl

theorem emitted (n : ℕ) (i : Fin m) :
    let input := Routine.home n a.tape
    let r := Box.home [] (store [i.val,t,g] [])
    let h := template a.tape g t
    (run zero move).program.OK input r () input r
      (h 4 ++ ((a.rows i).flatMap fun e => spell move h e.1 e.2) ++ (h 0 ++ h 5 ++ h 0))
      (clock zero move n m t g) := by
  intro input r h
  rw [← a.output_eq zero move i]
  exact (run zero move).correct n a.tape [i.val,t,g] [] _ rfl
    (by simp only [store_cons,store_nil,List.length_append,List.length_nil,Box.plen,Box.marks_len,room]
        omega)

end Catalog

end Directory

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
