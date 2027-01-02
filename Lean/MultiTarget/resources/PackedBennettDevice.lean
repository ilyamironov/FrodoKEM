/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in CSLib-LICENSE.
Original author: Samuel Schlesinger

Modified for this project. Lean 4.36 port of the De Morgan gate templates
and Bennett XOR construction in CslibFrontier/Computability/Circuit/Quantum/
Reversible.lean and ReversibleArith.lean, cslib-community/cslib-frontier
48326125909bb4936cc542bfe2571c8a462d8cc0. Use Local gates, typed postorder
operands, an additional bit comparison, and amplitude semantics here.
-/
import PackedBennett
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Bennett
open QuantumPuncture QuantumSparseStorage.Reversible Physical.HeaderGate StructExpr Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 740000
set_option maxRecDepth 8800
variable {H I : Type} {n : ℕ}

namespace Formula
variable (f : Formula I) (B : StructExpr.Bank I n) (H : Type)

/-- Evaluate into distinct ancillas, XOR a single bit, and uncompute.
The existing circuit semantics interprets undo as the reversed adjoint. -/
def bennettXorCodes :=
  let evalG := f.codes B H 0
  let copyG : List (Local H n) := [.cx (B.pos (f.last 0)) B.dst]
  evalG ++ copyG ++ undo evalG

theorem codes_le (k : ℕ) : (f.codes B H k).length ≤ 3 * f.nodes := by
  induction f generalizing k with
  | var => simp [codes,nodes]
  | bit v => cases v <;> simp [codes,nodes]
  | join g l r hl hr =>
    have u := hl k
    have v := hr (l.last k+1)
    cases g <;> simp only [codes,nodes,gateCodes,List.length_append,List.length_cons,
      List.length_nil] <;> omega

theorem length_bennettXorCodes_le : (f.bennettXorCodes B H).length ≤ 6 * f.nodes + 1 := by
  have h := f.codes_le B H 0
  simp only [bennettXorCodes,undo,List.length_append,List.length_reverse,List.length_map,
    List.length_cons,List.length_nil]
  omega

theorem codes_plain (k : ℕ) : ∀ g ∈ f.codes B H k, simple g := by
  induction f generalizing k with
  | var => simp [codes,simple,Local.gates,Local.scratch]
  | bit v => cases v <;> simp [codes,simple,Local.gates,Local.scratch]
  | join op l r hl hr =>
    intro g hg
    simp only [codes,List.mem_append] at hg
    rcases hg with (h|h)|h
    · exact hl _ _ h
    · exact hr _ _ h
    · cases op <;> simp only [gateCodes,List.mem_cons,List.not_mem_nil,or_false] at h
      · subst g; exact fun _ => ⟨rfl,rfl⟩
      all_goals rcases h with rfl|rfl|rfl <;> exact fun _ => ⟨rfl,rfl⟩

theorem clean : ∀ g ∈ f.bennettXorCodes B H, simple g := by
  intro g hg
  simp only [bennettXorCodes,List.mem_append,List.mem_singleton,undo,List.mem_map,
    List.mem_reverse] at hg
  rcases hg with (h|rfl)|⟨u,hu,rfl⟩
  · exact f.codes_plain B H _ _ h
  · exact fun _ => ⟨rfl,rfl⟩
  · have z := f.codes_plain B H _ _ hu
    cases u <;> exact z

theorem ok [Fintype H] (h : Good B) (x : Word n) (fr : Fresh B 0 x)
    (fit : f.last 0 < B.cap) :
    Goes (f.bennettXorCodes B H) x (put x B.dst (f.eval (x ∘ B.src))) := by
  obtain ⟨y,r,v⟩ := f.codes_ok H h 0 x fr fit
  have z := r.forward false
  rw [put_off,put_off] at z
  have mid := copy H y (h.far _ fit.le)
  rw [v] at mid
  exact (z.cat mid).cat (r.forward _).rev

abbrev Layout := Hardware.Wiring I Unit (Fin (f.nodes+1)) n

def position (w : f.Layout (n:=n)) : StructExpr.Bank I n :=
  ⟨w.src,w.dst (),fun j => if h : j < f.nodes+1 then w.tmp ⟨j,h⟩ else w.dst (),f.nodes⟩

theorem position_at (w : f.Layout (n:=n)) (j : ℕ) (hj : j ≤ f.nodes) :
    (f.position w).pos j = w.tmp ⟨j,Nat.lt_succ_of_le hj⟩ := by
  simp only [position,dite_eq_left (show j < f.nodes+1 from Nat.lt_succ_of_le hj)]

theorem position_good (w : f.Layout (n:=n)) : Good (f.position w) := by
  refine ⟨w.apart (),?_,?_,?_⟩
  · intro i j hj; rw [f.position_at w j hj]; exact w.away _ _
  · intro j hj; rw [f.position_at w j hj]; exact (w.far _ _).symm
  · intro i j hi hj ne
    rw [f.position_at w i hi,f.position_at w j hj]
    exact w.tmp.injective.ne (fun he => ne (congrArg Fin.val he))

theorem put_unit (e : Unit ↪ Fin n) (x : Core H n) (v : Bool) :
    Hardware.add e x (fun _ => v) = (x.1, put x.2 (e ()) v) := by
  refine Prod.ext rfl ?_
  funext i
  change (Hardware.store _ _ _).2 i = put x.2 (e ()) v i
  by_cases h : i = e ()
  · subst i
    rw [Hardware.here,put_here]
  · rw [Hardware.other e x _ i (fun _ => Ne.symm h),other _ _ h]

def device : Hardware.Device (fun x (_ : Unit) => f.eval x) where
  Room := Fin (f.nodes+1)
  finite := inferInstance
  rank := inferInstanceAs (Rank (Fin (f.nodes+1)))
  gates := 6 * f.nodes + 1
  emit w H := f.bennettXorCodes (f.position w) H
  length w H := f.length_bennettXorCodes_le _ _
  plain w H := f.clean _ _
  ok w H _ x h s := by
    rw [put_unit]
    have fresh : Fresh (f.position w) 0 x.2 := by
      intro i _ hi
      rw [f.position_at w i hi]
      exact h _
    have fit : f.last 0 < (f.position w).cap := by
      have := f.pos
      change 0+(f.nodes-1) < f.nodes
      omega
    exact f.ok _ H (f.position_good w) x.2 fresh fit x.1 s

theorem device_bits : f.device.bits = f.nodes + 1 := Fintype.card_fin _
theorem device_gates : f.device.gates = 6 * f.nodes + 1 := rfl

end Formula

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Bennett
