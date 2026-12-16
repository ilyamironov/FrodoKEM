import FO.BankXor
import FO.RevScan

/-!
# Reversible routing of one decapsulation query

The initial permutation, the XOR query and the final permutation each have
the same schedule. Compute the route, use its value, then undo the computation.
The final permutation reuses one route for both of its workspace actions.
-/
noncomputable section
namespace FO.Poly
open Rev

variable {M R K W C X : Type} {q : ℕ}
abbrev RouteScratch (M : Type) (q : ℕ) := History (Option M) q × Option M
abbrev HashLabel (M R K W : Type) (q : ℕ) := K × R × Bank M R q × W

def emptyRoute (M : Type) (q : ℕ) : RouteScratch M q := (fun _ => none, none)

private lemma run_inverse_right (s : Gates X) (x : X) :
    run s (run (s.reverse.map Equiv.symm) x) = x := by
  simpa [← List.map_reverse, Function.comp_def] using run_inverse (s.reverse.map Equiv.symm) x

/-- A permutation on the two affected registers, leaving the middle registers unchanged. -/
def onHashPair (p : Equiv.Perm (K × W)) : Equiv.Perm (K × R × X × W) where
  toFun z := let y := p (z.1,z.2.2.2); (y.1,z.2.1,z.2.2.1,y.2)
  invFun z := let y := p.symm (z.1,z.2.2.2); (y.1,z.2.1,z.2.2.1,y.2)
  left_inv z := by simp
  right_inv z := by simp

/-- The first permutation uses one probe action, including the rejection
action when the route is empty. -/
def beforeD (a : Probe C (Option K) W) (b : Option M) : Equiv.Perm (K × W) :=
  Equiv.prodCongrRight (fun y => a.act (b.map (fun _ => y)))

/-- A missing route selects the fixed dummy address. -/
def queryD (k0 : K) (hx : CoinXor K k0) (m0 : M) (H : M → K) (b : Option M) :
    Equiv.Perm (K × W) :=
  (hx.act (H (b.getD m0))).prodCongr (Equiv.refl W)

/-- Both factors use the same route. The second is the inverse of a probe action. -/
def afterD (k0 : K) (a : Probe C (Option K) W) (b : Option M) : Equiv.Perm (K × W) :=
  Equiv.prodCongrRight (fun y => (a.act (b.map (fun _ => k0))).trans
    (a.act (b.map (fun _ => y))).symm)

variable [DecidableEq C]

def scanRoute (E : M → R → C) (c0 c : C) (t : Tape M R q) : Option M :=
  (run (routeScan E c0 c t) (emptyRoute M q)).2

lemma scanRoute_eq (E : M → R → C) (c0 c : C) (t : Tape M R q) :
    scanRoute E c0 c t = route E c0 c t := by
  simp [scanRoute, emptyRoute, routeScan_correct]

def scanHashD (q : ℕ) (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    Probe M K (R × Bank M R q × W) where
  addr z := (scanRoute E c0 (a.addr z.2.2) z.2.1.1.1).getD m0
  act y := (Equiv.refl R).prodCongr (Equiv.prodCongrRight fun d =>
    a.pullback fun c => (scanRoute E c0 c d.1.1).map (fun _ => y))
  fixed y z := by
    change (scanRoute E c0 (a.addr (a.act _ z.2.2)) z.2.1.1.1).getD m0 = _
    rw [a.fixed]

theorem scanHashD_eq (q : ℕ) (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    scanHashD q m0 E c0 a = bankHashD q m0 E c0 a := by
  simp only [scanHashD, scanRoute_eq, bankHashD]

/-- Run the scan on scratch while treating the full basis label as a control. -/
def scanControl (q : ℕ) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (z : HashLabel M R K W q) : Gates (RouteScratch M q) :=
  routeScan E c0 (a.addr z.2.2.2) z.2.2.1.1.1

def routePerm (q : ℕ) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    Equiv.Perm (RouteScratch M q × HashLabel M R K W q) where
  toFun z := (run (scanControl q E c0 a z.2) z.1,z.2)
  invFun z := (run ((scanControl q E c0 a z.2).reverse.map Equiv.symm) z.1,z.2)
  left_inv z := by simp only [run_inverse]
  right_inv z := by simp only [run_inverse_right]

/-- Compute once, operate on the key and workspace, and reverse the scan. -/
def scanPhase (q : ℕ) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (p : Option M → Equiv.Perm (K × W)) :
    Equiv.Perm (RouteScratch M q × HashLabel M R K W q) :=
  let f := routePerm q E c0 a
  let body : Equiv.Perm (RouteScratch M q × HashLabel M R K W q) :=
    Equiv.prodCongrRight fun s => onHashPair (p s.2)
  (f.trans body).trans f.symm

/-- The ciphertext remains fixed across the body, so reversing the scan
clears both the result and the entire suffix history. -/
theorem scanPhase_clean (q : ℕ) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (p : Option M → Equiv.Perm (K × W)) (hp : ∀ b u, a.addr (p b u).2 = a.addr u.2)
    (z : HashLabel M R K W q) :
    scanPhase q E c0 a p (emptyRoute M q,z) =
      (emptyRoute M q,onHashPair (p (scanRoute E c0 (a.addr z.2.2.2) z.2.2.1.1.1)) z) := by
  obtain ⟨y,r,d,w⟩ := z
  let b := scanRoute E c0 (a.addr w) d.1.1
  let out := onHashPair (p b) (y,r,d,w)
  apply (routePerm q E c0 a).symm_apply_eq.mpr
  change (run (routeScan E c0 (a.addr w) d.1.1) (emptyRoute M q),out) =
    (run (routeScan E c0 (a.addr (p b (y,w)).2) d.1.1) (emptyRoute M q),out)
  rw [hp]

theorem scanHashBefore_clean (q : ℕ) (m0 : M) (E : M → R → C) (c0 : C)
    (a : Probe C (Option K) W) (z : HashLabel M R K W q) :
    scanPhase q E c0 a (beforeD a) (emptyRoute M q,z) =
      (emptyRoute M q, hashBefore (scanHashD q m0 E c0 a) z) := by
  rw [scanPhase_clean _ _ _ _ _ (fun b u => a.fixed (b.map (fun _ => u.1)) u.2)]
  rfl

theorem scanHashQuery_clean (q : ℕ) (k0 : K) (hx : CoinXor K k0) (m0 : M)
    (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) (H : M → K)
    (z : HashLabel M R K W q) :
    scanPhase q E c0 a (queryD k0 hx m0 H) (emptyRoute M q,z) =
      (emptyRoute M q,hx.act (H ((scanHashD q m0 E c0 a).addr z.2)) z.1,z.2) := by
  rw [scanPhase_clean _ _ _ _ _ (fun _ _ => rfl)]
  rfl

theorem scanHashAfter_clean (q : ℕ) (k0 : K) (m0 : M) (E : M → R → C) (c0 : C)
    (a : Probe C (Option K) W) (z : HashLabel M R K W q) :
    scanPhase q E c0 a (afterD k0 a) (emptyRoute M q,z) =
      (emptyRoute M q,hashAfter k0 (scanHashD q m0 E c0 a) z) := by
  have hp : ∀ (b : Option M) (u : K × W), a.addr (afterD k0 a b u).2 = a.addr u.2 := by
    intro b u
    change a.addr ((a.act (b.map (fun _ => u.1))).symm
      (a.act (b.map (fun _ => k0)) u.2)) = _
    rw [a.fixed_symm, a.fixed]
  rw [scanPhase_clean _ _ _ _ _ hp]
  obtain ⟨y,r,d,w⟩ := z
  let b := scanRoute E c0 (a.addr w) d.1.1
  let w' := a.act (b.map (fun _ => k0)) w
  change (emptyRoute M q,y,r,d,(a.act (b.map (fun _ => y))).symm w') =
    (emptyRoute M q,y,r,d,(a.act ((scanRoute E c0 (a.addr w') d.1.1).map (fun _ => y))).symm w')
  rw [show a.addr w' = a.addr w from a.fixed _ _]

lemma scanHashD_apply (q : ℕ) (m0 : M) (E : M → R → C) (c0 : C)
    (a : Probe C (Option K) W) (y : K) (r : R) (d : Bank M R q) (w : W) :
    (scanHashD q m0 E c0 a).act y (r,d,w) =
      (r,d,a.act ((scanRoute E c0 (a.addr w) d.1.1).map (fun _ => y)) w) := rfl

lemma scanHashD_symm (q : ℕ) (m0 : M) (E : M → R → C) (c0 : C)
    (a : Probe C (Option K) W) (y : K) (r : R) (d : Bank M R q) (w : W) :
    ((scanHashD q m0 E c0 a).act y).symm (r,d,w) =
      (r,d,(a.act ((scanRoute E c0 (a.addr w) d.1.1).map (fun _ => y))).symm w) := rfl

lemma scanHashAfter_apply (q : ℕ) (k0 : K) (m0 : M) (E : M → R → C) (c0 : C)
    (a : Probe C (Option K) W) (y : K) (r : R) (d : Bank M R q) (w : W) :
    hashAfter k0 (scanHashD q m0 E c0 a) (y,r,d,w) =
      let b := scanRoute E c0 (a.addr w) d.1.1
      (y,r,d,(a.act (b.map (fun _ => y))).symm (a.act (b.map (fun _ => k0)) w)) := by
  change (y, ((scanHashD q m0 E c0 a).act y).symm
    ((scanHashD q m0 E c0 a).act k0 (r,d,w))) = _
  rw [scanHashD_apply, scanHashD_symm, a.fixed]

/-- Cost of the two lists of scan gates in a phase, excluding its body. -/
lemma scanPhase_scan_length (q : ℕ) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (z z' : HashLabel M R K W q) :
    (scanControl q E c0 a z).length +
      ((scanControl q E c0 a z').reverse.map Equiv.symm).length = 2 * (2 * (q+1) + 1) := by
  simp only [scanControl, List.length_map, List.length_reverse, routeScan_length]
  omega

end FO.Poly
