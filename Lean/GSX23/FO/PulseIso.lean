import FO.Hardware

/-!
# Isometries of the hardware

Every pulse preserves squared norm and subtraction on the entire label
space, including states with an occupied cache or an unsorted bank.
-/
noncomputable section
namespace FO.Poly

variable {I J M R K C W : Type} {ℓ n q : ℕ}

private lemma invol_iso [Fintype I] (f : I → I) (hf : Function.Involutive f) :
    Iso (fun u z => u (f z)) :=
  permute_iso (hf.toPerm f)

private lemma xor_iso [Fintype R] [Fintype K] [Fintype I] (k0 : K) (hx : CoinXor K k0)
    (r0 : R) (gx : CoinXor R r0) (g : M → R) (H : M → K) (p : XorGate M R K I) :
    Iso (xorGate k0 hx r0 gx g H p) := by
  cases p with
  | localOp A h => exact h
  | coins addr =>
    apply invol_iso (fun z : K × R × I => (z.1, gx.act (g (addr z.2.2)) z.2.1, z.2.2))
    intro z
    simp only [gx.inv]
  | hash addr =>
    apply invol_iso (fun z : K × R × I => (hx.act (H (addr z.2)) z.1, z.2))
    intro z
    simp only [hx.inv]

/-- A block diagonal operation, indexed by an unchanged cache. -/
private lemma controlled_iso [Fintype I] [Fintype J] (B : J → Vec I → Vec I)
    (h : ∀ j, Iso (B j)) :
    Iso (fun u (z : J × I) => B z.1 (fun i => u (z.1,i)) z.2) := by
  constructor
  · intro u v
    funext ⟨j,i⟩
    exact congrFun ((h j).1 (fun i => u (j,i)) (fun i => v (j,i))) i
  · intro u
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (h j).2 (fun i => u (j,i))

variable [Fintype W] [Fintype M]

private def cellOp (u : State M (Bits ℓ) W q) : State M (Bits ℓ) W q :=
  fun z => reflectRun (fun r => u (workCell z.1 r,z.2)) z.1.1.2

private lemma cellOp_iso : Iso (cellOp (M:=M) (W:=W) (ℓ:=ℓ) (q:=q)) := by
  constructor
  · intro u v
    funext ⟨z,w⟩
    simp only [cellOp, reflectRun_eq, Pi.sub_apply]
    exact congrFun (reflectCell_iso.1 (fun r => u (workCell z r,w))
      (fun r => v (workCell z r,w))) z.1.2
  · intro u
    unfold mass
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun w _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type_right]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [cellOp, reflectRun_eq]
    exact Finset.sum_congr rfl fun t _ => reflectCell_iso.2 (fun r => u (((t,r),s),w))

private lemma hash_phase_iso (q : ℕ) (p : Option M → Equiv.Perm (Bits n × W)) :
    Iso (fun (u : Vec (Label M W ℓ n q)) z => u (z.1, onHashPair (p z.1.1) z.2)) := by
  let e : Equiv.Perm (Label M W ℓ n q) := Equiv.prodCongrRight fun j => onHashPair (p j.1)
  exact permute_iso e

variable [LinearOrder M] [DecidableEq C]

theorem hardware_iso (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n) (p : Pulse M C W ℓ n) :
    Iso (hardware q m0 E c0 g H p) := by
  rw [hardware_eq]
  cases p with
  | source A h => exact onI_iso (onI_iso (onI_iso (bankRow_iso q h)))
  | load a | preH a | callH a | postH a =>
    rw [pulse]
    exact onI_iso (xor_iso _ _ _ _ _ _ _)
  | test a =>
    let f : Label M W ℓ n q → Label M W ℓ n q := fun ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      ((m,s,flipFlag b (decide (E (a.addr w) r = c0))),k,r,d,w)
    apply invol_iso f
    rintro ⟨⟨m,s,b⟩,k,r,d,w⟩
    simp only [f,flip_twice]
  | exchange a =>
    let f : Label M W ℓ n q → Label M W ℓ n q := fun ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      ((m,s,b),k,r,if b then d else runExchange (a.addr w) d,w)
    apply invol_iso f
    rintro ⟨⟨m,s,b⟩,k,r,d,w⟩
    cases b <;> simp [f,runExchange_eq,exchange_involutive _ _]
  | cell =>
    let B : Cache M ℓ → Vec (Core M W ℓ n q) → Vec (Core M W ℓ n q) :=
      fun j u z => if j.2.2 then u z else onI (onI cellOp) u z
    apply controlled_iso B
    intro j
    cases hj : j.2.2
    · simp only [B,hj,Bool.false_eq_true,ite_false]
      exact onI_iso (onI_iso cellOp_iso)
    · simp only [B,hj,ite_true]
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | read a =>
    let f : Label M W ℓ n q → Label M W ℓ n q := fun ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      ((m,(Rev.run (readScan (a.addr w) d.1.1) (fun _ => none,s)).2,b),k,r,d,w)
    apply invol_iso f
    rintro ⟨⟨m,s,b⟩,k,r,d,w⟩
    simp only [f,readScan_correct,toggle_twice]
  | act a =>
    let e : Equiv.Perm (Label M W ℓ n q) := Equiv.prodCongrRight fun j =>
      (Equiv.refl _).prodCongr (Equiv.prodCongrRight fun r =>
        (Equiv.refl _).prodCongr (a.withBlank.act (if j.2.2 then some r else j.2.1)))
    exact permute_iso e
  | route a =>
    let f : Label M W ℓ n q → Label M W ℓ n q := fun ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      (((Rev.run (routeScan E c0 (a.addr w) d.1.1) (fun _ => none,m)).2,s,b),k,r,d,w)
    apply invol_iso f
    rintro ⟨⟨m,s,b⟩,k,r,d,w⟩
    simp only [f,routeScan_correct,toggle_twice]
  | before a => exact hash_phase_iso q (beforeD a)
  | query => exact hash_phase_iso q (queryD _ (bitsXor n) m0 H)
  | after a => exact hash_phase_iso q (afterD (bitsZero n) a)

end FO.Poly
