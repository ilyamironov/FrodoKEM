import FO.Passive

/-!
# Hash queries of the passive simulation

The decapsulation circuit uses the public table lookup as a control. On a hit
it queries the matching message. On a miss it addresses an arbitrary public
message, bypasses the hash answer, and applies the local rejection permutation.
-/
noncomputable section
open scoped Classical
namespace FO

variable {M R C W K : Type}

/-- An ordinary hash probe lifted through the two private registers. -/
def liftHash (a : Probe M K W) : Probe M K (Big M R W) where
  addr z := a.addr z.2.2
  act y := (Equiv.refl R).prodCongr ((Equiv.refl (DB M R)).prodCongr (a.act y))
  fixed y z := a.fixed y z.2.2

/-- A further control on a decapsulation probe. The outer `none` bypasses the
action entirely, whereas `some none` produces the rejection response. -/
def enabledD (a : Probe C (Option K) W) : Probe C (Option (Option K)) W where
  addr := a.addr
  act v := v.elim (Equiv.refl W) a.act
  fixed v w := by
    cases v with
    | none => rfl
    | some k => exact a.fixed k w

def routeD (E : M → R → C) (c0 : C) (d : DB M R) (c : C) : Option M :=
  if c = c0 then none else lookup E c d

def hitD (E : M → R → C) (c0 : C) (y : K) (d : DB M R) (c : C) :
    Option (Option K) := if routeD E c0 d c = none then none else some (some y)

def missD (E : M → R → C) (c0 : C) (d : DB M R) (c : C) :
    Option (Option K) := if routeD E c0 d c = none then some none else none

def hashD (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    Probe M K (Big M R W) where
  addr z := (routeD E c0 z.2.1 (a.addr z.2.2)).getD m0
  act y := (Equiv.refl R).prodCongr (Equiv.prodCongrRight fun d =>
    (enabledD a).pullback (hitD E c0 y d))
  fixed y z := by
    change (routeD E c0 z.2.1 ((enabledD a).addr ((enabledD a).act
      (hitD E c0 y z.2.1 (a.addr z.2.2)) z.2.2))).getD m0 = _
    rw [Probe.fixed]
    rfl

variable [Fintype M] [DecidableEq M] [Fintype R] [Fintype W]

def compileH (a : Probe M K W) : List (Passive M R K (Big M R W)) :=
  [.hash (liftHash a)]

def compileD (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    List (Passive M R K (Big M R W)) :=
  [.localOp _ (onI_iso (readDB_iso (enabledD a) (missD E c0))),
   .hash (hashD m0 E c0 a)]

lemma compileH_correct (a : Probe M K W) (r0 : R) (g : M → R) (H : M → K) (u : St M R W) :
    execute (compileH a) (passiveGate g H) (inject0 r0 u) =
      inject0 r0 (row (readW a H) u) := rfl

lemma compileD_correct (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W)
    (r0 : R) (g : M → R) (H : M → K) (u : St M R W) :
    execute (compileD m0 E c0 a) (passiveGate g H) (inject0 r0 u) =
      inject0 r0 (readDB a (publicAns E c0 H) u) := by
  change readW (hashD m0 E c0 a) H
    (onI (readDB (enabledD a) (missD E c0)) (inject0 r0 u)) = _
  rw [onI_inject _ (readDB_iso _ _)]
  funext ⟨r,d,w⟩
  let y := H ((routeD E c0 d (a.addr w)).getD m0)
  change (if r = r0 then u (d, (enabledD a).act
      (missD E c0 d ((enabledD a).addr ((enabledD a).act (hitD E c0 y d (a.addr w)) w)))
      ((enabledD a).act (hitD E c0 y d (a.addr w)) w)) else 0) =
    (if r = r0 then u (d, a.act (publicAns E c0 H d (a.addr w)) w) else 0)
  rw [Probe.fixed]
  have he : publicAns E c0 H d (a.addr w) = (routeD E c0 d (a.addr w)).map H := by
    unfold publicAns routeD
    split <;> rfl
  rw [he]
  cases h : routeD E c0 d (a.addr w) <;> simp [missD, hitD, enabledD, y, h]

lemma compileH_g (a : Probe M K W) :
    (compileH (R:=R) a).countP Passive.isG = 0 := rfl
lemma compileH_h (a : Probe M K W) :
    (compileH (R:=R) a).countP Passive.isH = 1 := rfl
lemma compileD_g (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    (compileD m0 E c0 a).countP Passive.isG = 0 := rfl
lemma compileD_h (m0 : M) (E : M → R → C) (c0 : C) (a : Probe C (Option K) W) :
    (compileD m0 E c0 a).countP Passive.isH = 1 := rfl

end FO
