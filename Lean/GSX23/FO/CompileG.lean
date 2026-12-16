import FO.Passive
import FO.Rotation

/-!
# Two-query implementation of the challenge filter

The first query loads the external coins into a clean register. The middle
operation is a direct sum indexed by this register and contains no oracle.
Address preservation ensures that repeating the first query clears the register.
-/
noncomputable section
open scoped Classical
namespace FO

variable {M R W K : Type}

/-- An involutive translation of the coin register, e.g. bitwise XOR. -/
structure CoinXor (R : Type) (r0 : R) where
  act : R → Equiv.Perm R
  init : ∀ y, act y r0 = y
  inv : ∀ y t, act y (act y t) = t

private def loadProbe (r0 : R) (xor : CoinXor R r0) (a : Probe M R W) :
    Probe M R (Big M R W) where
  addr z := a.addr z.2.2
  act y := Equiv.prodCongr (xor.act y) (Equiv.refl _)
  fixed _ _ := rfl

private def loaded (a : Probe M R W) (g : M → R) (u : St M R W) :
    Vec (Big M R W) :=
  fun z => if z.1 = g (a.addr z.2.2) then u z.2 else 0

private lemma load_inject (r0 : R) (xor : CoinXor R r0) (a : Probe M R W)
    (g : M → R) (u : St M R W) :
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
    (g : M → R) (u : St M R W) :
    readW (loadProbe r0 xor a) g (loaded a g u) = inject0 r0 u := by
  rw [← load_inject r0 xor a g u]
  funext ⟨r,d,w⟩
  change inject0 r0 u (xor.act (g (a.addr w)) (xor.act (g (a.addr w)) r),d,w) = _
  rw [xor.inv]

private def ctrl (A : R → St M R W → St M R W) (v : Vec (Big M R W)) :
    Vec (Big M R W) := fun z => A z.1 (fun i => v (z.1,i)) z.2

private def actRead (test : M → R → Prop) (a : Probe M R W) (r : R) :
    St M R W → St M R W :=
  readDB a.withBlank (fun d x => if test x r then some r else d x)

private lemma ctrl_read (test : M → R → Prop) (a : Probe M R W)
    (g : M → R) (u : St M R W) :
    ctrl (actRead test a) (loaded a g u) =
      loaded a g (readDB a.withBlank (fun d x => if test x (g x) then some (g x) else d x) u) := by
  funext ⟨r,d,w⟩
  by_cases h : r = g (a.addr w)
  · subst r
    simp only [ctrl, actRead, readDB, loaded, show ∀ r w, a.addr (a.withBlank.act r w) = a.addr w from a.withBlank.fixed, show a.withBlank.addr = a.addr from rfl]
  · simp only [ctrl, actRead, readDB, loaded, show ∀ r w, a.addr (a.withBlank.act r w) = a.addr w from a.withBlank.fixed, show a.withBlank.addr = a.addr from rfl, ite_eq_right h]

variable [DecidableEq M] [Fintype R]

private def actRot (test : M → R → Prop) (a : Probe M R W) (r : R) :
    St M R W → St M R W :=
  rot (gAddr (fun x => test x r) a)

private lemma ctrl_rot (test : M → R → Prop) (a : Probe M R W)
    (g : M → R) (u : St M R W) :
    ctrl (actRot test a) (loaded a g u) =
      loaded a g (rot (gAddr (fun x => test x (g x)) a) u) := by
  funext ⟨r,d,w⟩
  by_cases h : r = g (a.addr w)
  · subst r
    simp [ctrl, actRot, rot, gAddr, loaded]
  · by_cases ht : test (a.addr w) r <;>
      simp [ctrl, actRot, rot, gAddr, loaded, h, ht, reflectCell]

variable [Fintype M] [Nonempty R] [Fintype W]

omit [Nonempty R] in
private lemma ctrl_iso (A : R → St M R W → St M R W) (h : ∀ r, Iso (A r)) :
    Iso (ctrl A) := by
  constructor
  · intro u v
    funext ⟨r,i⟩
    exact congrFun ((h r).1 (fun j => u (r,j)) (fun j => v (r,j))) i
  · intro u
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => (h r).2 (fun i => u (r,i))

def compileG (r0 : R) (xor : CoinXor R r0) (test : M → R → Prop) (a : Probe M R W) :
    List (Passive M R K (Big M R W)) :=
  let reflectGate : Passive M R K (Big M R W) :=
    .localOp _ (ctrl_iso (actRot test a) (fun _ => rot_iso _))
  let readGate : Passive M R K (Big M R W) :=
    .localOp _ (ctrl_iso (actRead test a) (fun _ => readDB_iso _ _))
  [.coins (loadProbe r0 xor a), reflectGate, readGate, reflectGate, .coins (loadProbe r0 xor a)]

lemma compileG_correct (r0 : R) (xor : CoinXor R r0) (test : M → R → Prop)
    (a : Probe M R W) (g : M → R) (H : M → K) (u : St M R W) :
    execute (compileG r0 xor test a) (passiveGate g H) (inject0 r0 u) =
      inject0 r0 (gOp (fun x => test x (g x)) g a u) := by
  simp only [execute, compileG, List.foldl_cons, List.foldl_nil, passiveGate,
    load_inject, ctrl_rot, ctrl_read, unload]
  rfl

lemma compileG_g (r0 : R) (xor : CoinXor R r0) (test : M → R → Prop) (a : Probe M R W) :
    (compileG (K := K) r0 xor test a).countP Passive.isG = 2 := by
  rfl

lemma compileG_h (r0 : R) (xor : CoinXor R r0) (test : M → R → Prop) (a : Probe M R W) :
    (compileG (K := K) r0 xor test a).countP Passive.isH = 0 := by
  simp [compileG, Passive.isH]

end FO
