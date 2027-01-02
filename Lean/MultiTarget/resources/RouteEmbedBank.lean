import RouteEmbed
import PhysSuffix
import StructObserveAtom

/-! A cell, a single live control bit, and the shared scratch suffix
inside the fixed physical register. Indices are independent of bit values. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
open Frodo QuantumPuncture
open HeaderGate Suffix
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 400000
variable {A : Type} {n a b H e k : ℕ}

abbrev size (n a b H e k : ℕ) := n + ((1 + (a + (b + (H*e + k)))) + 1)

def tail (n a b : ℕ) (j : Fin (H*e+k)) : Fin (size n a b H e k) :=
  Fin.natAdd n (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd a (Fin.natAdd b j))))

private theorem tail_inj (n a b : ℕ) :
    Function.Injective (tail (H:=H) (e:=e) (k:=k) n a b) := by
  intro i j h
  simpa [tail] using h

private theorem join_inj {r s : ℕ} (f : Fin r → A) (g : Fin s → A)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (apart : ∀ i j, f i ≠ g j) :
    Function.Injective (Fin.addCases (motive:=fun _ => A) f g) := by
  intro i j
  revert j
  refine Fin.addCases ?_ ?_ i <;> intro u j <;> refine Fin.addCases ?_ ?_ j <;>
    intro v <;> simp [hf.eq_iff,hg.eq_iff,apart,fun i j => (apart i j).symm]

variable (a b : ℕ) (target : Fin n) (i : Fin H)

/-- Only the selected row of `H` and the selected bit of `n` are exposed. -/
def route (e k : ℕ) : Fin ((e+1)+k) ↪ Fin (size n a b H e k) where
  toFun := Fin.addCases
    (Fin.addCases (fun j => tail n a b (Fin.castAdd k (finProdFinEquiv (i,j))))
      (fun _ => Fin.castAdd _ target))
    (fun j => tail n a b (Fin.natAdd (H*e) j))
  inj' := by
    apply join_inj
    · apply join_inj
      · intro j l eq
        have h := tail_inj n a b eq
        simpa using h
      · exact fun _ _ _ => Subsingleton.elim _ _
      · intro j _
        exact (ne _ _).symm
    · intro j l eq
      simpa using tail_inj n a b eq
    · intro u
      refine Fin.addCases ?_ ?_ u
      · intro j l
        rw [Fin.addCases_left]
        exact fun h => ne _ _ (tail_inj _ _ _ h)
      · intro j l
        rw [Fin.addCases_right]
        exact ne _ _

def rows (v : Fin H → Bits e) : Bits (H*e) :=
  fun j => v (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

def frame (x : Bits n) (c : Bits 1) (y : Bits a) (z : Bits b)
    (v : Fin H → Bits e) (s : Bits k) : Bits (size n a b H e k) :=
  concat (x, concat (concat (c,concat (y,concat (z,concat (rows v,s)))),fun _ => false))

theorem route_read (x : Bits n) (c : Bits 1) (y : Bits a) (z : Bits b)
    (v : Fin H → Bits e) (s : Bits k) (j : Fin ((e+1)+k)) :
    frame a b x c y z v s (route a b target i e k j) =
      packed (v i) (fun _ : Fin 1 => x target) s j := by
  refine Fin.addCases ?_ ?_ j
  · intro u
    refine Fin.addCases ?_ ?_ u <;> intro l <;>
      simp [frame,route,tail,low,high,rows,packed]
  · intro l
    simp [frame,route,tail,low,high,packed]

theorem frame_other (x : Bits n) (c : Bits 1) (y : Bits a) (z : Bits b)
    (v v' : Fin H → Bits e) (s : Bits k) (same : ∀ j, j ≠ i → v' j = v j)
    (l : Fin (size n a b H e k)) (off : ∀ j, route a b target i e k j ≠ l) :
    frame a b x c y z v s l = frame a b x c y z v' s l := by
  revert off
  unfold frame
  refine Fin.addCases ?_ ?_ l
  · intro u _; rw [low,low]
  intro u
  refine Fin.addCases ?_ ?_ u
  · intro u
    refine Fin.addCases ?_ ?_ u
    · intro j _; simp only [low,high]
    intro u
    refine Fin.addCases ?_ ?_ u
    · intro j _; simp only [low,high]
    intro u
    refine Fin.addCases ?_ ?_ u
    · intro j _; simp only [low,high]
    intro u
    refine Fin.addCases ?_ ?_ u
    · intro j miss
      obtain ⟨⟨r,t⟩,rfl⟩ := finProdFinEquiv.surjective j
      by_cases h : r = i
      · subst r
        exact (miss (Fin.castAdd k (Fin.castAdd 1 t)) (by simp [route,tail])).elim
      simp only [low,high,rows,Equiv.symm_apply_apply,same r h]
    · intro j _; simp only [low,high]
  · intro j _; simp only [high]

theorem place (hdr : A) (x : Bits n) (c : Bits 1) (y : Bits a) (z : Bits b)
    (v v' : Fin H → Bits e) (s : Bits k) (same : ∀ j, j ≠ i → v' j = v j) :
    Placement.put (route a b target i e k) (frame a b x c y z v s)
      (hdr, packed (v' i) (fun _ : Fin 1 => x target) s) =
      (hdr, frame a b x c y z v' s) :=
  Placement.put_eq _ _ _ _ rfl (fun j => (route_read a b target i x c y z v' s j).symm)
    (frame_other a b target i x c y z v v' s same)

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
