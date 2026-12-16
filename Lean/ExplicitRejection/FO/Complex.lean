import Mathlib.Basic.Complex.Basic
import FO.Circuit
import FO.Xor

/-!
# Simulation of complex amplitudes by real amplitudes

The extra Boolean coordinate records the real or imaginary component.
Each oracle is a permutation and acts identically on the two components.
For workspace operations we only use additivity and preservation of squared
norm. We do not need to assume complex homogeneity, since the proof works
even for the larger class of real-linear isometries.
-/

noncomputable section
open scoped Classical
namespace FO
variable {M R C K W X Y : Type}

abbrev CVec (W : Type) := W → ℂ

def cmass [Fintype W] (v : CVec W) := ∑ w, Complex.normSq (v w)

def ccut (win : W → Prop) (v : CVec W) : CVec W :=
  fun w => if win w then v w else 0

def realify (v : CVec W) : Vec (W × Bool) :=
  fun ⟨w,b⟩ => if b then (v w).im else (v w).re

private def pack (v : Vec (W × Bool)) : CVec W :=
  fun w => ⟨v (w,false), v (w,true)⟩

private lemma pack_realify (v : CVec W) : pack (realify v) = v := by
  funext w
  rfl

private lemma realify_pack (v : Vec (W × Bool)) : realify (pack v) = v := by
  funext ⟨w,b⟩
  cases b <;> rfl

private lemma realify_sub (u v : CVec W) : realify (u-v) = realify u - realify v := by
  funext ⟨w,b⟩
  cases b <;> rfl

private lemma pack_sub (u v : Vec (W × Bool)) : pack (u-v) = pack u - pack v := by
  funext w
  rfl

lemma realify_cut (win : W → Prop) (v : CVec W) :
    cut (fun z => win z.1) (realify v) = realify (ccut win v) := by
  funext ⟨w,b⟩
  by_cases hw : win w <;> simp [cut, ccut, realify, hw]

private def onBoth (a : Probe X Y W) : Probe X Y (W × Bool) where
  addr := fun z => a.addr z.1
  act := fun y => Equiv.prodCongr (a.act y) (Equiv.refl _)
  fixed := fun y z => a.fixed y z.1

def creadW (a : Probe X Y W) (f : X → Y) (v : CVec W) : CVec W :=
  fun w => v (a.act (f (a.addr w)) w)

private lemma realify_query (a : Probe X Y W) (f : X → Y) (v : CVec W) :
    readW (onBoth a) f (realify v) = realify (creadW a f v) := rfl

variable [Fintype W]

@[simp] lemma realify_mass (v : CVec W) : mass (realify v) = cmass v := by
  rw [mass, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [realify, Complex.normSq_apply, sq, add_comm]

def CIso (A : CVec W → CVec W) : Prop :=
  (∀ v u, A (v-u) = A v - A u) ∧ (∀ v, cmass (A v) = cmass v)

private lemma realify_iso {A : CVec W → CVec W} (h : CIso A) :
    Iso (fun v => realify (A (pack v))) := by
  constructor
  · intro u v
    simp only [pack_sub, h.1, realify_sub]
  · intro u
    rw [realify_mass, h.2, ← realify_mass (pack u), realify_pack]

inductive CGate (M R C K W : Type) [Fintype W] where
  | localOp (A : CVec W → CVec W) (h : CIso A)
  | coins (a : Probe M R W)
  | hash (a : Probe M K W)
  | decap (a : Probe C (Option K) W)

abbrev CProgram (M R C K W : Type) [Fintype W] := List (CGate M R C K W)

def CGate.isG : CGate M R C K W → Bool
  | .coins _ => true
  | _ => false

def CGate.isD : CGate M R C K W → Bool
  | .decap _ => true
  | _ => false

def CGate.isH : CGate M R C K W → Bool
  | .hash _ => true
  | _ => false

def crawGate (g : M → R) (H : M → K) (answer : C → Option K) :
    CGate M R C K W → CVec W → CVec W
  | .localOp A _ => A
  | .coins a => creadW a g
  | .hash a => creadW a H
  | .decap a => creadW a answer

def cexecute {T I : Type} (s : List T) (L : T → CVec I → CVec I) (u : CVec I) : CVec I :=
  s.foldl (fun v t => L t v) u

def realGate : CGate M R C K W → Gate M R C K (W × Bool)
  | .localOp A h => .localOp (fun v => realify (A (pack v))) (realify_iso h)
  | .coins a => .coins (onBoth a)
  | .hash a => .hash (onBoth a)
  | .decap a => .decap (onBoth a)

def realProgram (s : CProgram M R C K W) : Program M R C K (W × Bool) :=
  s.map realGate

@[simp] lemma realProgram_countG (s : CProgram M R C K W) :
    (realProgram s).countP Gate.isG = s.countP CGate.isG := by
  rw [realProgram, List.countP_map]
  congr 1
  funext a
  cases a <;> rfl

@[simp] lemma realProgram_countH (s : CProgram M R C K W) :
    (realProgram s).countP Gate.isH = s.countP CGate.isH := by
  rw [realProgram, List.countP_map]
  congr 1
  funext a
  cases a <;> rfl

@[simp] lemma realProgram_countD (s : CProgram M R C K W) :
    (realProgram s).countP Gate.isD = s.countP CGate.isD := by
  rw [realProgram, List.countP_map]
  congr 1
  funext a
  cases a <;> rfl

private lemma realify_step (a : CGate M R C K W) (g : M → R) (H : M → K)
    (answer : C → Option K) (v : CVec W) :
    rawGate g H answer (realGate a) (realify v) = realify (crawGate g H answer a v) := by
  cases a with
  | localOp A h => simp only [realGate, rawGate, crawGate, pack_realify]
  | coins q => exact realify_query q g v
  | hash q => exact realify_query q H v
  | decap q => exact realify_query q answer v

theorem realProgram_execute (s : CProgram M R C K W) (g : M → R) (H : M → K)
    (answer : C → Option K) (v : CVec W) :
    execute (realProgram s) (rawGate g H answer) (realify v) =
      realify (cexecute s (crawGate g H answer) v) := by
  induction s generalizing v with
  | nil => rfl
  | cons a s ih =>
    simp only [execute, cexecute, realProgram, List.map_cons, List.foldl_cons, realify_step]
    exact ih _

theorem realProgram_prob (s : CProgram M R C K W) (g : M → R) (H : M → K)
    (answer : C → Option K) (v : CVec W) (win : W → Prop) :
    mass (cut (fun z => win z.1) (execute (realProgram s) (rawGate g H answer) (realify v))) =
      cmass (ccut win (cexecute s (crawGate g H answer) v)) := by
  rw [realProgram_execute, realify_cut, realify_mass]

/-- The extra coordinate is left untouched by every hash call. -/
theorem realProgram_validH (k0 : K) (hx : CoinXor K k0) (s : CProgram M R C K W)
    (h : ∀ a, CGate.hash a ∈ s → ValidAction k0 hx a.act) :
    ∀ a, Gate.hash a ∈ realProgram s → ValidAction k0 hx a.act := by
  intro a ha
  obtain ⟨t, ht, e⟩ := List.mem_map.mp ha
  cases t with
  | hash b =>
    change Gate.hash (onBoth b) = _ at e
    cases e
    exact (h b ht).pair Bool
  | _ => contradiction

/-- The success action of a decapsulation call also retains its XOR law. -/
theorem realProgram_validD (k0 : K) (hx : CoinXor K k0) (s : CProgram M R C K W)
    (h : ∀ a, CGate.decap a ∈ s → ValidAction k0 hx (fun k => a.act (some k))) :
    ∀ a, Gate.decap a ∈ realProgram s → ValidAction k0 hx (fun k => a.act (some k)) := by
  intro a ha
  obtain ⟨t, ht, e⟩ := List.mem_map.mp ha
  cases t with
  | decap b =>
    change Gate.decap (onBoth b) = _ at e
    cases e
    exact (h b ht).pair Bool
  | _ => contradiction

end FO
