import FO.Physical

/-!
# External XOR queries on a finite bank

The coin register controls two rotations and one read. Its address is fixed
throughout these three local operations, so the second external query clears
the register. Both hash and decapsulation use a single ordinary hash query.
-/
noncomputable section
open scoped Classical
namespace FO.Poly

variable {M R C K W I : Type} {q : ℕ}

private def loadProbe (r0 : R) (xor : CoinXor R r0) (a : Probe M R W) :
    Probe M R (R × Bank M R q × W) where
  addr z := a.addr z.2.2
  act y := Equiv.prodCongr (xor.act y) (Equiv.refl _)
  fixed _ _ := rfl

private def loaded (a : Probe M R W) (g : M → R) (u : State M R W q) :
    Vec (R × Bank M R q × W) :=
  fun z => if z.1 = g (a.addr z.2.2) then u z.2 else 0

private lemma load_inject (r0 : R) (xor : CoinXor R r0) (a : Probe M R W)
    (g : M → R) (u : State M R W q) :
    readW (loadProbe r0 xor a) g (inject0 r0 u) = loaded a g u := by
  funext ⟨r,d,w⟩
  have h : xor.act (g (a.addr w)) r = r0 ↔ r = g (a.addr w) := by
    constructor
    · intro e
      calc r = xor.act (g (a.addr w)) (xor.act (g (a.addr w)) r) := (xor.inv _ _).symm
           _ = _ := by rw [e, xor.init]
    · intro e
      exact (congrArg (xor.act (g (a.addr w))) (e.trans (xor.init _).symm)).trans (xor.inv _ _)
  change (if xor.act (g (a.addr w)) r = r0 then u (d,w) else 0) = _
  simp only [h, loaded]

private lemma unload (r0 : R) (xor : CoinXor R r0) (a : Probe M R W)
    (g : M → R) (u : State M R W q) :
    readW (loadProbe r0 xor a) g (loaded a g u) = inject0 r0 u := by
  rw [← load_inject r0 xor a g u]
  funext ⟨r,d,w⟩
  change inject0 r0 u (xor.act (g (a.addr w)) (xor.act (g (a.addr w)) r),d,w) = _
  rw [xor.inv]

def bankCtrl (q : ℕ) (A : R → State M R W q → State M R W q) (v : Vec (R × Bank M R q × W)) :
    Vec (R × Bank M R q × W) := fun z => A z.1 (fun i => v (z.1,i)) z.2

variable [LinearOrder M]

def bankActRead (q : ℕ) (test : M → R → Prop) (a : Probe M R W) (r : R) :
    State M R W q → State M R W q :=
  bankRead a.withBlank (fun d x => if test x r then some r else findKey x (unpack d))

private lemma ctrl_read (test : M → R → Prop) (a : Probe M R W)
    (g : M → R) (u : State M R W q) :
    bankCtrl q (bankActRead q test a) (loaded a g u) =
      loaded a g (bankRead a.withBlank (fun d x => if test x (g x) then some (g x) else findKey x (unpack d)) u) := by
  funext ⟨r,d,w⟩
  by_cases h : r = g (a.addr w)
  · subst r
    simp only [bankCtrl, bankActRead, bankRead, loaded, show ∀ r w, a.addr (a.withBlank.act r w) = a.addr w from a.withBlank.fixed, show a.withBlank.addr = a.addr from rfl]
  · simp only [bankCtrl, bankActRead, bankRead, loaded, show ∀ r w, a.addr (a.withBlank.act r w) = a.addr w from a.withBlank.fixed, show a.withBlank.addr = a.addr from rfl, ite_eq_right h]

variable [Fintype R]

def bankActRot (q : ℕ) (test : M → R → Prop) (a : Probe M R W) (r : R) :
    State M R W q → State M R W q :=
  bankRot (gAddr (fun x => test x r) a)

private lemma ctrl_rot (test : M → R → Prop) (a : Probe M R W)
    (g : M → R) (u : State M R W q) :
    bankCtrl q (bankActRot q test a) (loaded a g u) =
      loaded a g (bankRot (gAddr (fun x => test x (g x)) a) u) := by
  funext ⟨r,d,w⟩
  by_cases h : r = g (a.addr w)
  · subst r
    simp [bankCtrl, bankActRot, bankRot, gAddr, loaded]
  · by_cases ht : test (a.addr w) r <;>
      simp [bankCtrl, bankActRot, bankRot, gAddr, loaded, h, ht, reflectCell]

variable [Fintype M] [Fintype W]
omit [LinearOrder M] in
lemma bankCtrl_iso (A : R → State M R W q → State M R W q) (h : ∀ r, Iso (A r)) :
    Iso (bankCtrl q A) := by
  constructor
  · intro u v
    funext ⟨r,i⟩
    exact congrFun ((h r).1 (fun j => u (r,j)) (fun j => v (r,j))) i
  · intro u
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => (h r).2 (fun i => u (r,i))

variable [Fintype K]

private lemma onI_uniform [Fintype I] {A : Vec I → Vec I} (h : Iso A) (u : Vec I) :
    onI A (uniformScratch (K:=K) u) = uniformScratch (A u) := by
  funext ⟨z,i⟩
  exact congrFun (scale_iso h u (Real.sqrt (Fintype.card K))⁻¹) i

omit [LinearOrder M] in
private lemma coin_uniform (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (g : M → R) (H : M → K) (a : Probe M R W) (v : Vec (R × Bank M R q × W)) :
    xorGate k0 hx r0 gx g H (.coins (fun i => a.addr i.2)) (uniformScratch v) =
      uniformScratch (readW (loadProbe r0 gx a) g v) := rfl

section Coin
variable [Nonempty R]

def bankCompileG (q : ℕ) (test : M → R → Prop) (a : Probe M R W) :
    List (XorGate M R K (Bank M R q × W)) :=
  let reflectGate : XorGate M R K (Bank M R q × W) :=
    .localOp _ (onI_iso (bankCtrl_iso (bankActRot q test a) (fun _ => bankRot_iso q _)))
  let readGate : XorGate M R K (Bank M R q × W) :=
    .localOp _ (onI_iso (bankCtrl_iso (bankActRead q test a) (fun _ => bankRead_iso _ _)))
  [.coins (fun i => a.addr i.2), reflectGate, readGate, reflectGate, .coins (fun i => a.addr i.2)]

lemma bankCompileG_correct (q : ℕ) (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (test : M → R → Prop) (a : Probe M R W) (g : M → R) (H : M → K) (u : State M R W q) :
    execute (bankCompileG q test a) (xorGate k0 hx r0 gx g H) (uniformScratch (inject0 r0 u)) =
      uniformScratch (inject0 r0 (bankG q (fun x => test x (g x)) g a u)) := by
  have hrot := bankCtrl_iso (bankActRot q test a) (fun _ => bankRot_iso q _)
  have hread := bankCtrl_iso (bankActRead q test a) (fun _ => bankRead_iso _ _)
  simp only [execute, bankCompileG, List.foldl_cons, List.foldl_nil]
  rw [coin_uniform k0 hx r0 gx g H a, load_inject]
  simp only [xorGate.eq_1]
  rw [onI_uniform hrot, ctrl_rot, onI_uniform hread, ctrl_read, onI_uniform hrot,
    ctrl_rot, coin_uniform k0 hx r0 gx g H a, unload]
  rfl
end Coin

def bankLiftHash (q : ℕ) (a : Probe M K W) : Probe M K (R × Bank M R q × W) where
  addr z := a.addr z.2.2
  act y := (Equiv.refl R).prodCongr ((Equiv.refl _).prodCongr (a.act y))
  fixed y z := a.fixed y z.2.2

omit [LinearOrder M] [Fintype M] [Fintype R] [Fintype K] [Fintype W] in
lemma bankLiftHash_valid (k0 : K) (hx : CoinXor K k0) (a : Probe M K W)
    (ha : ValidAction k0 hx a.act) :
    ValidAction k0 hx (bankLiftHash (R:=R) q a).act := by
  rintro y z ⟨r,d,w⟩
  exact congrArg (fun w => (r,d,w)) (ha y z w)

variable [DecidableEq C]

/-- The dummy address is public. On a miss the action is independent of the key
and directly performs the rejection permutation. -/
def bankHashD (q : ℕ) (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    Probe M K (R × Bank M R q × W) where
  addr z := (route E c0 (a.addr z.2.2) z.2.1.1.1).getD m0
  act y := (Equiv.refl R).prodCongr (Equiv.prodCongrRight fun d =>
    a.pullback fun c => (route E c0 c d.1.1).map (fun _ => y))
  fixed y z := by
    change (route E c0 (a.addr (a.act _ z.2.2)) z.2.1.1.1).getD m0 = _
    rw [a.fixed]

omit [LinearOrder M] [Fintype M] [Fintype R] [Fintype K] [Fintype W] in
lemma bankHashD_valid (k0 : K) (hx : CoinXor K k0)
    (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (ha : ValidAction k0 hx (fun k => a.act (some k))) :
    ValidAction k0 hx (bankHashD q m0 E c0 a).act := by
  rintro y z ⟨r,d,w⟩
  let ans (v : K) (w' : W) := (route E c0 (a.addr w') d.1.1).map (fun _ => v)
  let w₁ := a.act (ans k0 w) w
  let w₂ := (a.act (ans z w₁)).symm w₁
  change (r,d,a.act (ans (hx.act y z) w₂) w₂) = (r,d,a.act (ans y w) w)
  dsimp only [w₂, w₁, ans]
  simp only [a.fixed_symm, a.fixed]
  cases route E c0 (a.addr w) d.1.1 with
  | none => simp
  | some x => exact congrArg (fun w => (r,d,w)) (ha y z w)

omit [LinearOrder M] [Fintype M] [Fintype R] [Fintype K] [Fintype W] in
lemma bankHashD_read (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (r0 : R) (H : M → K) (u : State M R W q) :
    readW (bankHashD q m0 E c0 a) H (inject0 r0 u) =
      inject0 r0 (bankRead a (bankAnswer q E c0 H) u) := by
  funext ⟨r,d,w⟩
  let b := route E c0 (a.addr w) d.1.1
  change (if r = r0 then u (d,a.act (b.map (fun _ => H (b.getD m0))) w) else 0) =
    (if r = r0 then u (d,a.act (b.map H) w) else 0)
  cases b <;> rfl

def bankCompileHash (q : ℕ) (k0 : K) (a : Probe M K (R × Bank M R q × W)) :
    List (XorGate M R K (Bank M R q × W)) :=
  [.localOp _ (permute_iso (hashBefore a)), .hash a.addr, .localOp _ (permute_iso (hashAfter k0 a))]

omit [LinearOrder M] in
lemma bankCompileHash_correct (q : ℕ) (k0 : K) (hx : CoinXor K k0) (r0 : R)
    (gx : CoinXor R r0) (a : Probe M K (R × Bank M R q × W)) (ha : ValidAction k0 hx a.act)
    (g : M → R) (H : M → K) (u : Vec (R × Bank M R q × W)) :
    execute (bankCompileHash q k0 a) (xorGate k0 hx r0 gx g H) (uniformScratch u) =
      uniformScratch (readW a H u) :=
  readW_xor k0 hx a ha H u

variable [Nonempty R]

/-- The functions chosen for the circuit are independent of both external oracles. -/
def bankCompile (q : ℕ) (k0 : K) (_hx : CoinXor K k0) (r0 : R) (_gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (t : Gate M R C K W) :
    List (XorGate M R K (Bank M R q × W)) :=
  match t with
  | .localOp _ h => [.localOp _ (onI_iso (onI_iso (bankRow_iso q h)))]
  | .coins a => bankCompileG q (fun x r => E x r = c0) a
  | .hash a => bankCompileHash q k0 (bankLiftHash q a)
  | .decap a => bankCompileHash q k0 (bankHashD q m0 E c0 a)

theorem bankCompile_correct (q : ℕ) (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (t : Gate M R C K W) (ht : t.Valid k0 hx)
    (g : M → R) (H : M → K) (u : State M R W q) :
    execute (bankCompile q k0 hx r0 gx m0 E c0 t) (xorGate k0 hx r0 gx g H)
      (uniformScratch (inject0 r0 u)) =
        uniformScratch (inject0 r0 (bankGate q E c0 g H t u)) := by
  cases t with
  | localOp A h =>
    simp only [bankCompile, execute, List.foldl_cons, List.foldl_nil, xorGate, bankGate]
    rw [onI_uniform (onI_iso (bankRow_iso q h)), onI_inject r0 (bankRow_iso q h)]
  | coins a => exact bankCompileG_correct q k0 hx r0 gx (fun x r => E x r = c0) a g H u
  | hash a =>
    exact bankCompileHash_correct q k0 hx r0 gx (bankLiftHash q a)
      (bankLiftHash_valid k0 hx a ht) g H (inject0 r0 u)
  | decap a =>
    rw [bankCompile, bankCompileHash_correct q k0 hx r0 gx _
      (bankHashD_valid k0 hx m0 E c0 a ht), bankHashD_read]
    rfl

theorem bankCompile_g (q : ℕ) (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (t : Gate M R C K W) :
    (bankCompile q k0 hx r0 gx m0 E c0 t).countP XorGate.isG = 2 * (if t.isG then 1 else 0) := by
  cases t <;> rfl

theorem bankCompile_h (q : ℕ) (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (t : Gate M R C K W) :
    (bankCompile q k0 hx r0 gx m0 E c0 t).countP XorGate.isH =
      (if t.isH then 1 else 0) + (if t.isD then 1 else 0) := by
  cases t <;> rfl

end FO.Poly
