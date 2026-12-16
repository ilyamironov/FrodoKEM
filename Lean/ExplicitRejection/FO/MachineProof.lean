import FO.MachineD

/-! Each instruction expands to a sequence of machine pulses that restores
the three temporary registers. The proof checks equality at every output
basis label, including all labels with nonblank scratch. -/
noncomputable section
namespace FO.Poly
variable {M C W J I : Type} {ℓ n : ℕ}

lemma onI_fresh [Fintype I] [DecidableEq J] (j : J) {A : Vec I → Vec I}
    (ha : Iso A) (u : Vec I) : onI A (fresh j u) = fresh j (A u) := by
  have hz : A 0 = 0 := by simpa using ha.1 0 0
  funext ⟨b,i⟩
  by_cases h : b = j
  · simp only [onI,fresh,h,ite_true]
  · simp only [onI,fresh,ite_eq_right h]
    exact congrFun hz i

variable [Fintype W] [Fintype M] [LinearOrder M] [DecidableEq C]
variable (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n)

theorem exec_reflect (a : Probe M (Bits ℓ) W) (u : Vec (Core M W ℓ n q)) :
    execute (expand (.reflect a)) (pulse q m0 E c0 g H) (fresh (clean M ℓ) u) =
      fresh (clean M ℓ) (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.reflect a)) u) := by
  funext ⟨⟨m,s,b⟩,k,r,d,w⟩
  simp only [expand, execute, List.foldl_cons, List.foldl_nil, pulse, flip_twice, lower,
    xorGate, fresh, onI, bankCtrl, scanRot]
  cases b <;> by_cases h : E (a.addr w) r = c0 <;>
    simp [flipFlag,h, clean, reflectRun_eq]
  all_goals
    try split_ifs
  all_goals simp [reflectCell]

theorem exec_reply (a : Probe M (Bits ℓ) W) (u : Vec (Core M W ℓ n q)) :
    execute (expand (.reply a)) (pulse q m0 E c0 g H) (fresh (clean M ℓ) u) =
      fresh (clean M ℓ) (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.reply a)) u) := by
  funext ⟨⟨m,s,b⟩,k,r,d,w⟩
  have ha : ∀ y, a.addr (a.withBlank.act y w) = a.addr w := fun y => a.withBlank.fixed y w
  simp only [expand, execute, List.foldl_cons, List.foldl_nil, pulse, readScan_correct,
    ha, flip_twice, toggle_twice, lower, xorGate]
  by_cases hj : (m,s,b) = clean M ℓ
  · simp only [clean, Prod.mk.injEq] at hj
    obtain ⟨rfl,rfl,rfl⟩ := hj
    simp [fresh, clean,flipFlag,onI,bankCtrl,scanRead,readUse_clean]
  · simp only [fresh,ite_eq_right hj]

theorem exec_one (o : Op M C W ℓ n) (u : Vec (Core M W ℓ n q)) :
    execute (expand o) (pulse q m0 E c0 g H) (fresh (clean M ℓ) u) =
      fresh (clean M ℓ) (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 o) u) := by
  cases o with
  | reflect a => exact exec_reflect q m0 E c0 g H a u
  | reply a => exact exec_reply q m0 E c0 g H a u
  | preD a => exact exec_preD q m0 E c0 g H a u
  | callD a => exact exec_callD q m0 E c0 g H a u
  | postD a => exact exec_postD q m0 E c0 g H a u
  | source A h => exact onI_fresh _ (onI_iso (onI_iso (bankRow_iso q h))) _
  | preH a => exact onI_fresh _ (permute_iso (hashBefore (bankLiftHash q a))) _
  | postH a => exact onI_fresh _ (permute_iso (hashAfter (bitsZero n) (bankLiftHash q a))) _
  | load a | callH a =>
    funext ⟨j,k,r,d,w⟩
    rfl

theorem machine_eval (s : Tree (Gate M (Bits ℓ) C (Bits n) W) W) (win : W → Prop)
    (u : Vec (Core M W ℓ n q)) :
    ((s.bindGates emit).bindGates expand).eval (pulse q m0 E c0 g H) (fun z => z.2.2.2.2) win
      (fresh (clean M ℓ) u) =
    (bankTree q _ (bitsXor n) _ (bitsXor ℓ) m0 E c0 s).eval
      (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H) (fun z => z.2.2.2) win u := by
  refine (eval_clean (clean M ℓ) expand (pulse q m0 E c0 g H)
    (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H ∘ lower q m0 E c0)
    (fun z => z.2.2.2) win (exec_one q m0 E c0 g H) (s.bindGates emit) u).trans ?_
  rw [eval_relabel, lower_tree]

end FO.Poly
