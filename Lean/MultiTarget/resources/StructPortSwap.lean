import MatFetch

/-! Compile conditional recodings of a fixed-size port into controlled
header transpositions. Ordering is independent of oracle values. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly MatrixOracle.Fetch
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ} {h : Tape p} {T : Table p}

def permute (c : Fin w) : List (Header p) → Equiv.Perm (Header p) → List (Op p w)
  | [], _ => []
  | i :: is, σ =>
    permute c is (σ.trans (Equiv.swap i (σ i))) ++ [.localGate (.swap i (σ i) c)]

private theorem finish (c : Fin w) (i j r : Header p) (u : Bits w) :
    Pull h T [.localGate (.swap i j c)] (r,u) ((if u c then Equiv.swap i j r else r),u) := by
  intro ψ
  change ψ (Local.swapHeader i j c ((if u c then Equiv.swap i j r else r),u)) = _
  cases e : u c <;> simp [Local.swapHeader,e]
  have cancel {d : DecidableEq (Header p)} (e : DecidableEq (Header p)) :
      @Equiv.swap _ d i j (@Equiv.swap _ e i j r) = r := by
    rw [Subsingleton.elim e d]; simp
  exact congrArg (fun s => ψ (s,u)) (cancel _)

private theorem factor_ok (c : Fin w) (r : Header p) (u : Bits w)
    (xs : List (Header p)) (σ : Equiv.Perm (Header p))
    (fix : ∀ z, z ∉ xs → σ z = z) :
    Pull h T (permute c xs σ) (r,u) ((if u c then σ r else r),u) := by
  induction xs generalizing σ with
  | nil =>
    rw [fix r (by simp),ite_self]
    intro ψ; rfl
  | cons i xs ih =>
    have stable (z : Header p) (hz : z ∉ xs) :
        (σ.trans (Equiv.swap i (σ i))) z = z := by
      rw [Equiv.trans_apply]
      by_cases e : z = i
      · subst z; exact Equiv.swap_apply_right _ _
      have f := fix z (by simp [e,hz])
      have fi : z ≠ σ i := fun eq => e (σ.injective (f.trans eq))
      rw [f,Equiv.swap_apply_of_ne_of_ne e fi]
    have step := (ih _ stable).next (finish c i (σ i) _ u)
    rw [permute]
    cases e : u c <;> simpa [e] using step

def route (c : Fin w) (σ : Equiv.Perm (Header p)) := permute c Finset.univ.toList σ

theorem route_ok (c : Fin w) (σ : Equiv.Perm (Header p)) (r : Header p) (u : Bits w) :
    Pull h T (route c σ) (r,u) ((if u c then σ r else r),u) :=
  factor_ok c r u _ σ (by simp)

theorem route_length (c : Fin w) (σ : Equiv.Perm (Header p)) :
    (route c σ).length = Fintype.card (Header p) := by
  have aux (xs : List (Header p)) (π : Equiv.Perm (Header p)) :
      (permute c xs π).length = xs.length := by
    induction xs generalizing π with
    | nil => rfl
    | cons i xs ih => rw [permute,List.length_append,ih,List.length_cons];rfl
  rw [route,aux,Finset.length_toList,Finset.card_univ]

theorem join_work (g r : List (Op p w)) (v x y : ℕ) :
    (block (g++r)).weighted v x y + y =
      (block g).weighted v x y + (block r).weighted v x y := by
  induction g with
  | nil => exact Nat.add_comm _ _
  | cons a g ih =>
    rw [List.cons_append,block,block,Program.weighted,Program.weighted,Nat.add_assoc,
        ih,Nat.add_assoc]

theorem route_work (c : Fin w) (σ : Equiv.Perm (Header p)) (v x y : ℕ) :
    (block (route c σ)).weighted v x y = Fintype.card (Header p) * y + y := by
  have aux (xs : List (Header p)) (π : Equiv.Perm (Header p)) :
      (block (permute c xs π)).weighted v x y = xs.length*y + y := by
    induction xs generalizing π with
    | nil => simp [permute]; rfl
    | cons i xs ih =>
      rw [permute,List.length_cons,Nat.succ_mul]
      have h := join_work (permute c xs (π.trans (Equiv.swap i (π i))))
        [.localGate (.swap i (π i) c)] v x y
      rw [ih] at h
      have single : (block (p:=p) [.localGate (.swap i (π i) c)]).weighted v x y = y+y := rfl
      rw [single] at h
      omega
  rw [route,aux,Finset.length_toList,Finset.card_univ]

end
end Frodo.Security.SeedOnly.UniformGate.StructPort
