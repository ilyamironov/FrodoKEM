import FO.Tree
import FO.Run
import FO.TreeCompile

/-!
# Purification and realification with adaptive measurements

A branch acts on the workspace alone, so its two unnormalized outcome
vectors still have exactly the same table encoding. The argument applies
separately to the (possibly different) continuations. In the complex case
the branch tests ignore the extra Boolean coordinate.
-/

noncomputable section
namespace FO
variable {M R W C K I T : Type}

section Exact

variable [Fintype M] [DecidableEq M] [Fintype R]

private lemma pure_cut (p : W → Prop) (u : (M → R) → Vec W) :
    cut (fun z => p z.2) (pureTable u) = pureTable (fun t => cut p (u t)) := by
  funext ⟨d,w⟩
  by_cases h : p w <;> simp [cut, pureTable, h]

variable [Nonempty R] [Fintype W]

private lemma tree_exact_exec (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) (s : Tree (Gate M R C K W) W)
    (u : (M → R) → Vec W) (win : W → Prop) :
    s.eval (exactGate E D m (E m (g m)) g H) Prod.snd win (pureTable u) =
      avg (fun t : M → R =>
        let f := Function.update t m (g m)
        s.eval (rawGate f H (explicitAns E D (E m (g m)) f H)) id win (u t)) := by
  induction s generalizing u with
  | stop => exact pure_mass u win
  | step a s ih =>
    rw [Tree.eval, exact_step]
    exact ih _
  | branch p a b ha hb =>
    simp only [Tree.eval, Function.comp_def, id_eq]
    rw [pure_cut p u, pure_cut (fun w => ¬p w) u, ha, hb, ← avg_add]

theorem tree_exact_run (E : M → R → C) (D : C → Option M) (m : M)
    (g : M → R) (H : M → K) (s : Tree (Gate M R C K W) W)
    (v : Vec W) (win : W → Prop) :
    s.eval (exactGate E D m (E m (g m)) g H) Prod.snd win (blank v) =
      avg (fun t : M → R =>
        let f := Function.update t m (g m)
        s.eval (rawGate f H (explicitAns E D (E m (g m)) f H)) id win v) := by
  rw [← pure_blank, tree_exact_exec]

end Exact

def Tree.ceval [Fintype I] (L : T → CVec I → CVec I) (obs : I → W)
    (win : W → Prop) : Tree T W → CVec I → ℝ
  | .stop, u => cmass (ccut (win ∘ obs) u)
  | .step t s, u => s.ceval L obs win (L t u)
  | .branch p a b, u =>
    a.ceval L obs win (ccut (p ∘ obs) u) + b.ceval L obs win (ccut (fun i => ¬p (obs i)) u)

variable [Fintype W]

def realTree : Tree (CGate M R C K W) W → Tree (Gate M R C K (W × Bool)) (W × Bool)
  | .stop => .stop
  | .step t s => .step (realGate t) (realTree s)
  | .branch p a b => .branch (fun z => p z.1) (realTree a) (realTree b)

theorem tree_real_prob (s : Tree (CGate M R C K W) W) (g : M → R) (H : M → K)
    (answer : C → Option K) (v : CVec W) (win : W → Prop) :
    (realTree s).eval (rawGate g H answer) id (fun z => win z.1) (realify v) =
      s.ceval (crawGate g H answer) id win v := by
  induction s generalizing v with
  | stop =>
    change mass (cut (fun z => win z.1) (realify v)) = cmass (ccut win v)
    rw [realify_cut, realify_mass]
  | step a s ih =>
    have h : rawGate g H answer (realGate a) (realify v) =
        realify (crawGate g H answer a v) := realProgram_execute [a] g H answer v
    rw [realTree, Tree.eval, Tree.ceval, h, ih]
  | branch p a b ha hb =>
    simp only [realTree, Tree.eval, Tree.ceval, Function.comp_def, id_eq]
    rw [realify_cut p, realify_cut (fun w => ¬p w), ha, hb]

private lemma realTree_cost (s : Tree (CGate M R C K W) W)
    (f : Gate M R C K (W × Bool) → Bool) (g : CGate M R C K W → Bool)
    (h : ∀ a, f (realGate a) = g a) : (realTree s).cost f = s.cost g := by
  induction s with
  | stop => rfl
  | step a s ih => rw [realTree, Tree.cost, Tree.cost, h, ih]
  | branch p a b ha hb => rw [realTree, Tree.cost, Tree.cost, ha, hb]

@[simp] lemma realTree_costG (s : Tree (CGate M R C K W) W) :
    (realTree s).cost Gate.isG = s.cost CGate.isG :=
  realTree_cost s _ _ (fun a => by cases a <;> rfl)

@[simp] lemma realTree_costH (s : Tree (CGate M R C K W) W) :
    (realTree s).cost Gate.isH = s.cost CGate.isH :=
  realTree_cost s _ _ (fun a => by cases a <;> rfl)

@[simp] lemma realTree_costD (s : Tree (CGate M R C K W) W) :
    (realTree s).cost Gate.isD = s.cost CGate.isD :=
  realTree_cost s _ _ (fun a => by cases a <;> rfl)

def CGate.Valid (k0 : K) (hx : CoinXor K k0) : CGate M R C K W → Prop
  | .hash a => ValidAction k0 hx a.act
  | .decap a => ValidAction k0 hx (fun k => a.act (some k))
  | _ => True

theorem realTree_valid (k0 : K) (hx : CoinXor K k0) (s : Tree (CGate M R C K W) W)
    (h : s.All (CGate.Valid k0 hx)) : (realTree s).All (Gate.Valid k0 hx) := by
  induction s with
  | stop => trivial
  | step a s ih =>
    rw [Tree.All] at h
    rw [realTree, Tree.All]
    refine ⟨?_, ih h.2⟩
    cases a with
    | localOp | coins => trivial
    | hash a => exact (ValidAction.pair (P := a.act) h.1 Bool)
    | decap a => exact (ValidAction.pair (P := fun k => a.act (some k)) h.1 Bool)
  | branch p a b ha hb =>
    rw [Tree.All] at h
    rw [realTree, Tree.All]
    exact ⟨ha h.1, hb h.2⟩

end FO
