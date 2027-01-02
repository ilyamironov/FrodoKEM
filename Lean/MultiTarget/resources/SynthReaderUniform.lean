import SynthReaderTemplate
import ReaderObsBind

/-! Standalone binary machine. Width comes from the unary size, row and
operation limit from two length fields in the template row. All three
registers are initialized and erased by the machine. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

namespace Directory
variable {γ : Type} [Fintype γ] {m t g : ℕ}

open Box

def letReg {d : ℕ} {f : ∀ _ : ℕ, List Bool → List ℕ → ℕ}
    {out : ∀ _ : ℕ, List Bool → List ℕ → List Bool}
    (a : Counter raw d f) (b : Script raw (d+1) out) :
    Script raw d (fun n x r => out n x (f n x r::r)) where
  program := a.program.bind fun _ => b.program.bind fun _ => erase
  time n R :=
    let t := a.time n R
    let M := R+2*t+1
    t + (b.time n M + (M+1)*(50*(M+1)))
  poly h := by
    have t := a.poly h
    have m := (h.add ((Poly.const 2).mul t)).add (Poly.const 1)
    have u := m.add (Poly.const 1)
    exact t.add ((b.poly m).add (u.mul ((Poly.const 50).mul u)))
  correct n x ctx r R e leR := by
    let t := a.time n R
    let M := R+2*t+1
    let k := f n x ctx
    obtain ⟨le,firstOp⟩ := a.correct (α:=Bool) n x ctx r R e leR
    have hk : k ≤ t := le
    have body := b.correct n x (k::ctx) r M (by simp [e])
      (by simp only [store_cons,List.length_append,plen,marks_len,M]; omega)
    rw [store_cons] at body
    have drop := erase_ok (α:=Bool) (Routine.home n x) (marks k) (store ctx r) M
      (by simp only [plen,marks_len,M];omega)
    rw [marks_len] at drop
    have bound := Nat.mul_le_mul_right (50*(M+1)) (show k+1 ≤ M+1 by unfold M; omega)
    apply first firstOp
    rw [← List.append_nil (out n x (f n x ctx::ctx))]
    exact seq body (drop.weaken bound)

def unary : Unary (fun n => n) :=
  UniformCircuit.unary (fun _ (_ : Unit) => [])

def width : Counter raw 0 (fun n _ _ => n) :=
  (Counter.unary unary 1).congr (by intros; rw [one_mul])

def standalone (zero : γ) (move : γ → Bool) :
    Script raw 0 (fun n x _ => output zero move x n (numeral x n 2) (numeral x n 1)) :=
  let limit := number (Counter.reg (d := 1) 0) (Counter.const 2)
  let addr := number (Counter.reg (d := 2) 1) (Counter.const 1)
  letReg width (letReg limit (letReg addr (run zero move)))

def machine (zero : γ) (move : γ → Bool) := (standalone zero move).uniform

namespace Catalog
variable (a : Catalog γ m t g) (zero : γ) (f : ℕ → List Bool)
    (hz : Fintype.card γ ≤ g) (hf : ∀ i, (f i).length ≤ g) (i : Fin m)
    (hi : i.val+1 ≤ g+6) (move : γ → Bool)

theorem generated :
    let u := machine zero move
    let bs := (a.extend zero f hz hf (i.val+1) hi).tape
    u.machine.emits (g+6) bs (u.time (g+6))
      (f 4 ++ ((a.rows i).flatMap fun e => spell move f e.1 e.2) ++ (f 0 ++ f 5 ++ f 0)) := by
  intro u bs
  have h := u.generates (g+6) bs
  change u.machine.emits _ bs _ (output zero move bs (g+6) (numeral bs (g+6) 2)
    (numeral bs (g+6) 1)) at h
  obtain ⟨addr,limit⟩ := a.metadata zero f hz hf _ hi
  rw [← a.extended_output zero f hz hf _ hi move i]
  unfold bs at h
  rw [addr,limit] at h
  exact h

end Catalog

end Directory

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
