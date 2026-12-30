import IndexStream

/-! Initializing the digest index queries the same cached oracle as the
online phase. Distinct user indices may have equal keys or digests. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games Figure5Game
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
variable {u : ℕ} {PK C M S D R K SS O : Type}
variable (k : Keys u D M S C) (w : Wire PK C M S D K K) (pub : Fin u → PK)

private theorem relaxWarm {p : Plan O u M C} {n t v e t' v' : ℕ}
    (h : p.Fits n t v e) (ht : t ≤ t') (hv : v ≤ v') : p.Fits n t' v' e := by
  induction p generalizing n t v e t' v' with
  | done => trivial
  | draw _ _ ih | challenge _ _ _ _ ih | read _ _ ih =>
    exact ⟨h.1,fun x => ih x (h.2 x) ht hv⟩
  | bill _ _ _ _ ih =>
    exact ⟨h.1.trans ht, h.2.1.trans hv, h.2.2.1, ih h.2.2.2
      (Nat.sub_le_sub_right ht _) (Nat.sub_le_sub_right hv _)⟩

private theorem tail_labels (xs : List (Fin u)) (i : Fin u) (hi : i ∉ xs)
    (dg : Fin u → D) (d : D) :
    Owners.ofList (labels k (Function.update dg i d)) xs = Owners.ofList (labels k dg) xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons,not_or] at hi
    obtain ⟨ne,no⟩ := hi
    rw [Owners.ofList,Owners.ofList,ih no]
    simp only [labels,Function.update_of_ne (Ne.symm ne)]

theorem warm_fits [Nonempty D] (xs : List (Fin u)) (nodup : xs.Nodup)
    (n t v e : ℕ) (cont : Owners u → Plan (Lazy.Cell D R SS K) u M C)
    (h : ∀ dg : Fin u → D, (cont (Owners.ofList (labels k dg) xs)).Fits n t v e) :
    (warm k w pub xs cont).Fits (n+xs.length) (t+xs.length*warmRate k)
      (v+xs.length*(k.digestWidth+4)) e := by
  induction xs generalizing n t v cont with
  | nil =>
    simpa only [warm,List.length_nil,Nat.zero_mul,Nat.add_zero,Owners.ofList] using
      h (fun _ => Classical.choice ‹Nonempty D›)
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nodup
    rw [warm,List.length_cons,Nat.succ_mul,Nat.succ_mul,
      show n + (xs.length+1) = (n+1) + xs.length by omega,
      show t + (xs.length*warmRate k+warmRate k) = (t+warmRate k)+xs.length*warmRate k by omega,
      show v + (xs.length*(k.digestWidth+4)+(k.digestWidth+4)) =
        (v+(k.digestWidth+4))+xs.length*(k.digestWidth+4) by omega]
    apply ih hn
    intro dg
    refine ⟨Nat.succ_pos _,?_⟩
    intro y
    have b := h (Function.update dg i y.1)
    rw [Owners.ofList,tail_labels k xs i hi] at b
    simp only [labels,Function.update_self] at b
    have len := k.digest_len y.1
    simp only [Plan.Fits,warmRate,Nat.add_sub_cancel,Nat.sub_zero]
    exact ⟨by omega,by omega, Nat.zero_le _,relaxWarm b (by omega) (by omega)⟩

theorem fixed_warm (xs : List (Fin u))
    (cont : Owners u → Plan (Lazy.Cell D R SS K) u M C)
    (T : Bits → Lazy.Cell D R SS K) :
    Lazy.fixed T (warm k w pub xs cont).tree =
      Lazy.fixed T (cont (Owners.ofList (labels k (fun i => (T (w.pk (pub i))).1)) xs)).tree := by
  induction xs generalizing cont with
  | nil => rfl
  | cons i xs ih =>
    rw [warm,ih]
    rfl

end
end Frodo.Security.Figure5Matching.Resources.Indexed
