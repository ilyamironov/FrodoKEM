import FO.Tree

/-!
# Passive XOR compilation under classical control

The compiler leaves each measurement and both of its continuations intact.
A cost bound thus charges calls on a single path, never the sum of both
branches. The two new response registers are restored before each measurement.
-/
noncomputable section
open scoped Classical
namespace FO
variable {M R C K W I T : Type}

def Gate.Valid [Fintype W] (k0 : K) (hx : CoinXor K k0) : Gate M R C K W → Prop
  | .hash a => ValidAction k0 hx a.act
  | .decap a => ValidAction k0 hx (fun k => a.act (some k))
  | _ => True

private lemma eval_prefix [Fintype I] (ts : List T) (s : Tree T W) (L : T → Vec I → Vec I)
    (obs : I → W) (win : W → Prop) (u : Vec I) :
    (ts.foldr Tree.step s).eval L obs win u = s.eval L obs win (execute ts L u) := by
  induction ts generalizing u with
  | nil => rfl
  | cons t ts ih => exact ih _

private lemma cost_prefix (ts : List T) (s : Tree T W) (active : T → Bool) :
    (ts.foldr Tree.step s).cost active = ts.countP active + s.cost active := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldr_cons, Tree.cost, ih, List.countP_cons]
    omega

variable [Fintype R] [Fintype K] [Fintype M] [DecidableEq M] [Nonempty R] [Fintype W]

def xorTree (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Tree (Gate M R C K W) W) :
    Tree (XorGate M R K (DB M R × W)) W :=
  s.bindGates (fun t => xorCompile k0 hx r0 gx m0 E c0 [t])

theorem xorTree_correct (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Tree (Gate M R C K W) W)
    (ha : s.All (Gate.Valid k0 hx)) (g : M → R) (H : M → K) (u : St M R W)
    (win : W → Prop) :
    (xorTree k0 hx r0 gx m0 E c0 s).eval (xorGate k0 hx r0 gx g H) (fun z => z.2.2.2)
        win (uniformScratch (inject0 r0 u)) =
      s.eval (simGate (fun x => E x (g x) = c0) g H (publicAns E c0 H)) Prod.snd win u := by
  let : Nonempty K := ⟨k0⟩
  have cut_eq (p : W → Prop) (v : St M R W) :
      cut (fun z => p z.2.2.2) (uniformScratch (K:=K) (inject0 r0 v)) =
        uniformScratch (inject0 r0 (cut (fun z => p z.2) v)) := by
    rw [cut_uniform (fun z : Big M R W => p z.2.2), cut_inject r0 (fun z : DB M R × W => p z.2)]
  unfold xorTree
  induction s generalizing u with
  | stop =>
    simp only [Tree.bindGates, Tree.eval, Function.comp_def, cut_eq, uniformScratch_mass,
      mass_inject]
  | step t s ih =>
    rw [Tree.All] at ha
    have hh : ∀ a, Gate.hash a ∈ [t] → ValidAction k0 hx a.act := by
      intro a h
      rw [← List.mem_singleton.mp h] at ha
      exact ha.1
    have hd : ∀ a, Gate.decap a ∈ [t] → ValidAction k0 hx (fun k => a.act (some k)) := by
      intro a h
      rw [← List.mem_singleton.mp h] at ha
      exact ha.1
    rw [Tree.bindGates, eval_prefix]
    rw [xorCompile_correct k0 hx r0 gx m0 E c0 [t] hh hd g H u]
    exact ih ha.2 _
  | branch p a b iha ihb =>
    rw [Tree.All] at ha
    simp only [Tree.bindGates, Tree.eval, Function.comp_def]
    rw [cut_eq p, cut_eq (fun w => ¬p w), iha ha.1, ihb ha.2]

theorem xorTree_g (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Tree (Gate M R C K W) W) :
    (xorTree k0 hx r0 gx m0 E c0 s).cost XorGate.isG = 2 * s.cost Gate.isG := by
  unfold xorTree
  induction s with
  | stop => rfl
  | step t s ih =>
    simp only [Tree.bindGates, Tree.cost, cost_prefix, xorCompile_g, ih,
      List.countP_cons, List.countP_nil]
    omega
  | branch p a b iha ihb =>
    rw [Tree.bindGates, Tree.cost, iha, ihb, Tree.cost]
    omega

theorem xorTree_h (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Tree (Gate M R C K W) W) :
    (xorTree k0 hx r0 gx m0 E c0 s).cost XorGate.isH ≤ s.cost Gate.isH + s.cost Gate.isD := by
  unfold xorTree
  induction s with
  | stop => exact le_rfl
  | step t s ih =>
    simp only [Tree.bindGates, Tree.cost, cost_prefix, xorCompile_h, List.countP_cons,
      List.countP_nil]
    omega
  | branch p a b iha ihb =>
    rw [Tree.bindGates, Tree.cost, Tree.cost, Tree.cost]
    omega

end FO
