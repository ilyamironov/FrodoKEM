import FO.Xor
import FO.Exact

/-!
# End-to-end compilation using only ordinary response registers

`XorGate` has a fixed `K` hash register and a fixed `R` coin register.
Neither query instruction takes an arbitrary response action. The query
address may be computed reversibly from the other workspace. All functions
chosen by the compiler are independent of the two external random functions.
-/
noncomputable section
open scoped Classical
namespace FO

variable {M R K I C W : Type}

/-- A coin query acts on the second register, a hash query on the first.
Only a local operation can depend on the entire basis label. -/
inductive XorGate (M R K I : Type) [Fintype K] [Fintype R] [Fintype I] where
  | localOp (A : Vec (K × R × I) → Vec (K × R × I)) (h : Iso A)
  | coins (addr : I → M)
  | hash (addr : R × I → M)

variable [Fintype R] [Fintype K]

section Lower
variable [Fintype I]

def XorGate.isG : XorGate M R K I → Bool
  | .coins _ => true
  | _ => false
def XorGate.isH : XorGate M R K I → Bool
  | .hash _ => true
  | _ => false

def xorGate (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (g : M → R) (H : M → K) : XorGate M R K I → Vec (K × R × I) → Vec (K × R × I)
  | .localOp A _ => A
  | .coins addr => fun u z => u (z.1, gx.act (g (addr z.2.2)) z.2.1, z.2.2)
  | .hash addr => fun u z => u (hx.act (H (addr z.2)) z.1, z.2)

private def lowerOne (k0 : K) (r0 : R) :
    Passive M R K (R × I) → List (XorGate M R K I)
  | .localOp _ h => [.localOp _ (onI_iso h)]
  | .coins a => [.coins (fun i => a.addr (r0,i))]
  | .hash a => [.localOp _ (permute_iso (hashBefore a)), .hash a.addr,
                .localOp _ (permute_iso (hashAfter k0 a))]

private def ValidCoin (r0 : R) (gx : CoinXor R r0) (a : Probe M R (R × I)) : Prop :=
  ∀ (r : R) (i : I) (y : R),
    a.addr (r,i) = a.addr (r0,i) ∧ a.act y (r,i) = (gx.act y r,i)

private lemma lower_one (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (g : M → R) (H : M → K) (t : Passive M R K (R × I))
    (hh : ∀ a, t = .hash a → ValidAction k0 hx a.act)
    (hg : ∀ a, t = .coins a → ValidCoin r0 gx a) (u : Vec (R × I)) :
    execute (lowerOne k0 r0 t) (xorGate k0 hx r0 gx g H) (uniformScratch u) =
      uniformScratch (passiveGate g H t u) := by
  cases t with
  | localOp A h =>
    funext ⟨z,i⟩
    exact congrFun (scale_iso h u (Real.sqrt (Fintype.card K))⁻¹) i
  | coins a =>
    funext ⟨z,r,i⟩
    change (Real.sqrt (Fintype.card K))⁻¹ * u (gx.act (g (a.addr (r0,i))) r,i) =
      (Real.sqrt (Fintype.card K))⁻¹ * u (a.act (g (a.addr (r,i))) (r,i))
    rw [(hg a rfl r i r).1, (hg a rfl r i _).2]
  | hash a => exact readW_xor k0 hx a (hh a rfl) H u

private lemma lower_correct (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (g : M → R) (H : M → K) (ts : List (Passive M R K (R × I)))
    (hh : ∀ a, Passive.hash a ∈ ts → ValidAction k0 hx a.act)
    (hg : ∀ a, Passive.coins a ∈ ts → ValidCoin r0 gx a) (u : Vec (R × I)) :
    execute (ts.flatMap (lowerOne k0 r0)) (xorGate k0 hx r0 gx g H) (uniformScratch u) =
      uniformScratch (execute ts (passiveGate g H) u) := by
  induction ts generalizing u with
  | nil => rfl
  | cons t ts ih =>
    have step := lower_one k0 hx r0 gx g H t
      (fun a ht => hh a (List.mem_cons.mpr (.inl ht.symm)))
      (fun a ht => hg a (List.mem_cons.mpr (.inl ht.symm))) u
    simp only [execute] at step
    simp only [execute, List.flatMap_cons, List.foldl_append, List.foldl_cons, step]
    exact ih (fun a ha => hh a (List.mem_cons_of_mem _ ha))
      (fun a ha => hg a (List.mem_cons_of_mem _ ha)) _

private lemma lower_g (k0 : K) (r0 : R) (ts : List (Passive M R K (R × I))) :
    (ts.flatMap (lowerOne k0 r0)).countP XorGate.isG = ts.countP Passive.isG := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
    cases t <;> simp [lowerOne, XorGate.isG, Passive.isG, Nat.add_comm]

private lemma lower_h (k0 : K) (r0 : R) (ts : List (Passive M R K (R × I))) :
    (ts.flatMap (lowerOne k0 r0)).countP XorGate.isH = ts.countP Passive.isH := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
    cases t <;> simp [lowerOne, List.countP_cons, XorGate.isH, Passive.isH, Nat.add_comm]

omit [Fintype R] [Fintype I] in
lemma cut_uniform (win : I → Prop) (u : Vec I) :
    cut (fun z => win z.2) (uniformScratch (K:=K) u) = uniformScratch (cut win u) := by
  funext ⟨k,i⟩
  by_cases h : win i <;> simp [cut, uniformScratch, h]
end Lower

variable [Fintype M] [DecidableEq M] [Nonempty R] [Fintype W]

omit [Fintype K] in
private lemma compile_coin (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Program M R C K W) :
    ∀ a, Passive.coins a ∈ compile r0 gx m0 E c0 s → ValidCoin r0 gx a := by
  intro a ha
  obtain ⟨t,_,ha⟩ := List.mem_flatMap.mp ha
  cases t with
  | localOp A h =>
    change Passive.coins a ∈ [Passive.localOp _ (onI_iso (row_iso h))] at ha
    simp at ha
  | coins b =>
    change Passive.coins a ∈ compileG (K:=K) r0 gx (fun x r => E x r = c0) b at ha
    simp [compileG] at ha
    subst a
    exact fun _ _ _ => ⟨rfl,rfl⟩
  | hash b =>
    change Passive.coins a ∈ compileH b at ha
    simp [compileH] at ha
  | decap b =>
    change Passive.coins a ∈ compileD m0 E c0 b at ha
    simp [compileD] at ha

def xorCompile (k0 : K) (_hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Program M R C K W) :
    List (XorGate M R K (DB M R × W)) :=
  (compile r0 gx m0 E c0 s).flatMap (lowerOne k0 r0)

/-- Equality of the entire state. The hash register returns to its uniform state
and the coin register to zero, disentangled from the remaining workspace. -/
theorem xorCompile_correct (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Program M R C K W)
    (hh : ∀ a, Gate.hash a ∈ s → ValidAction k0 hx a.act)
    (hd : ∀ a, Gate.decap a ∈ s → ValidAction k0 hx (fun k => a.act (some k)))
    (g : M → R) (H : M → K) (u : St M R W) :
    execute (xorCompile k0 hx r0 gx m0 E c0 s) (xorGate k0 hx r0 gx g H)
      (uniformScratch (inject0 r0 u)) =
    uniformScratch (inject0 r0 (execute s
      (simGate (fun x => E x (g x) = c0) g H (publicAns E c0 H)) u)) := by
  unfold xorCompile
  rw [lower_correct k0 hx r0 gx g H _ (compile_valid k0 hx r0 gx m0 E c0 s hh hd)
    (compile_coin r0 gx m0 E c0 s), compile_correct]

theorem xorCompile_g (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Program M R C K W) :
    (xorCompile k0 hx r0 gx m0 E c0 s).countP XorGate.isG = 2 * s.countP Gate.isG := by
  rw [xorCompile, lower_g, compile_g]

theorem xorCompile_h (k0 : K) (hx : CoinXor K k0) (r0 : R) (gx : CoinXor R r0)
    (m0 : M) (E : M → R → C) (c0 : C) (s : Program M R C K W) :
    (xorCompile k0 hx r0 gx m0 E c0 s).countP XorGate.isH =
      s.countP Gate.isH + s.countP Gate.isD := by
  rw [xorCompile, lower_h, compile_h]

end FO
