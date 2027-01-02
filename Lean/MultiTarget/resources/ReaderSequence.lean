import ReaderColumn

/-! Three offsets and a finite instruction. Programs may have a
different number of instructions for every packet and register file.
The natural offsets themselves never have to be stored in finite control. -/
namespace Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
open Box
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 7500
variable {X : ℕ → Type} {input : ∀ n, X n → Bits} {d : ℕ} {γ : Type}

abbrev Instruction (γ : Type) := ℕ × ℕ × ℕ × γ

inductive Part (γ : Type) where
  | a | b | c
  | tag (read : γ → ℕ)

def Part.project : Part γ → Instruction γ → ℕ
  | .a, t => t.1
  | .b, t => t.2.1
  | .c, t => t.2.2.1
  | .tag f, t => f t.2.2.2

abbrev SequenceAt (γ : Type) (X : ℕ → Type) := ∀ n, X n → List ℕ → List (Instruction γ)

structure Indexed (input : ∀ n, X n → Bits) (d : ℕ) (zero : γ)
    (v : SequenceAt γ X) where
  proj : ∀ j : Part γ, Column input d (j.project (0,0,0,zero))
    (fun n x r => (v n x r).map j.project)

namespace Indexed
variable {zero : γ} {v w : SequenceAt γ X}

def congr (a : Indexed input d zero v)
    (eq : ∀ n x r, r.length = d → v n x r = w n x r) : Indexed input d zero w :=
  ⟨fun j => (a.proj j).congr fun n x r h => congrArg (List.map j.project) (eq n x r h)⟩

def count (a : Indexed input d zero v) :
    Counter input d (fun n x r => (v n x r).length) :=
  (a.proj .a).count.congr (by intros;rw [List.length_map])

def nil : Indexed input d zero (fun _ _ _ => []) := ⟨fun _ => Column.nil⟩

def single [Fintype γ] {f g h : ∀ n, X n → List ℕ → ℕ} {t : ∀ n, X n → List ℕ → γ}
    (a : Counter input d f) (b : Counter input d g) (c : Counter input d h)
    (tag : Read input d t) :
    Indexed input d zero (fun n x r => [(f n x r,g n x r,h n x r,t n x r)]) where
  proj j := by
    cases j with
    | a => exact Column.single a
    | b => exact Column.single b
    | c => exact Column.single c
    | tag f => exact Column.single (tag.counter f)

def append (a : Indexed input d zero v) (b : Indexed input d zero w) :
    Indexed input d zero (fun n x r => v n x r ++ w n x r) :=
  ⟨fun j => ((a.proj j).append (b.proj j)).congr (by intros; rw [List.map_append])⟩

def reverse (a : Indexed input d zero v) :
    Indexed input d zero (fun n x r => (v n x r).reverse) :=
  ⟨fun j => (a.proj j).reverse.congr (by intros; rw [List.map_reverse])⟩

def replace (f : γ → γ) (g : Instruction γ) : Instruction γ := (g.1,g.2.1,g.2.2.1,f g.2.2.2)

def retag (a : Indexed input d zero v) (f : γ → γ) (hf : f zero = zero) :
    Indexed input d zero (fun n x r => (v n x r).map (replace f)) where
  proj j := by
    cases j with
    | a => exact (a.proj .a).congr (by intros; rw [List.map_map]; rfl)
    | b => exact (a.proj .b).congr (by intros; rw [List.map_map]; rfl)
    | c => exact (a.proj .c).congr (by intros; rw [List.map_map]; rfl)
    | tag g =>
      have b := a.proj (.tag (g ∘ f))
      change Column _ _ (g (f zero)) _ at b
      rw [hf] at b
      exact b.congr (by intros; rw [List.map_map]; rfl)

def choose {t : ∀ n, X n → List ℕ → Bool} (test : Read input d t)
    (a : Indexed input d zero v) (b : Indexed input d zero w) :
    Indexed input d zero (fun n x r => if t n x r then v n x r else w n x r) :=
  ⟨fun j => (Column.choose test (a.proj j) (b.proj j)).congr (by
    intro n x r _
    cases t n x r <;> rfl)⟩

def select {δ : Type} [Fintype δ] {t : ∀ n, X n → List ℕ → δ} (test : Read input d t)
    {arms : δ → SequenceAt γ X} (a : ∀ b, Indexed input d zero (arms b)) :
    Indexed input d zero (fun n x r => arms (t n x r) n x r) where
  proj j := {
    count := test.branchCounter (body:=fun b n x ctx => ((arms b n x ctx).map j.project).length)
      (fun b => ((a b).proj j).count)
    cell := test.weaken.branchCounter (body:=fun b n x ctx =>
      (((arms b n x ctx.tail).map j.project)[atReg 0 ctx]?).getD (j.project (0,0,0,zero)))
      (fun b => ((a b).proj j).cell) }

def atPos (_a : Indexed input d zero v) (n : ℕ) (x : X n) (r : List ℕ) :=
  ((v n x r.tail)[atReg 0 r]?).getD (0,0,0,zero)

def number (a : Indexed input d zero v) (j : Part γ) :
    Counter input (d+1) (fun n x r => j.project (a.atPos n x r)) :=
  (a.proj j).cell.congr (by
    intro n x r _
    simp only [List.getElem?_map,atPos]
    cases (v n x r.tail)[atReg 0 r]? <;> rfl)

def tagAt [Fintype γ] (a : Indexed input d zero v) :
    Read input (d+1) (fun n x r => (a.atPos n x r).2.2.2) :=
  let e := Fintype.equivFin γ
  let rank := a.number (.tag (fun t => (e t).val))
  let decode := fun i : Fin (Fintype.card γ+1) =>
    if h : i.val < Fintype.card γ then e.symm ⟨i.val,h⟩ else zero
  ((Read.truncate (Fintype.card γ) rank).map decode).congr (by
    intro n x r _
    let t := (a.atPos n x r).2.2.2
    change decode (cap _ (e t).val) = t
    have h := (e t).isLt
    simp only [decode,cap,min_eq_left h.le,dite_eq_left h,Fin.eta,Equiv.symm_apply_apply])

end Indexed
end
end Frodo.Security.Simulation.UniformCircuit.Routine.Streaming
