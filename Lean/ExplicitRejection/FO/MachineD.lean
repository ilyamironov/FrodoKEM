import FO.Machine
import FO.CleanTree

/-!
# Decapsulation pulses on the cache

Each of the three phases toggles the route word, uses it as a control and
toggles it again. The amplitude identity also covers all nonblank output
labels. These have no support when the input cache starts clean.
-/
noncomputable section
namespace FO.Poly
open Rev

variable {M C W : Type} {ℓ n : ℕ} [DecidableEq C]

private def routeStep (q : ℕ) (E : M → Bits ℓ → C) (c0 : C)
    (a : Probe C (Option (Bits n)) W) (z : Label M W ℓ n q) : Label M W ℓ n q :=
  let b := (run (routeScan E c0 (a.addr z.2.2.2.2) z.2.2.2.1.1.1)
    (fun _ => none,z.1.1)).2
  ((b,z.1.2),z.2)

private def phaseStep (q : ℕ) (p : Option M → Equiv.Perm (Bits n × W))
    (z : Label M W ℓ n q) : Label M W ℓ n q :=
  (z.1,onHashPair (p z.1.1) z.2)

variable [LinearOrder M]

private theorem exec_phase (q : ℕ) (E : M → Bits ℓ → C) (c0 : C)
    (a : Probe C (Option (Bits n)) W) (p : Option M → Equiv.Perm (Bits n × W))
    (hp : ∀ b u, a.addr (p b u).2 = a.addr u.2) (u : Vec (Core M W ℓ n q)) :
    (fun z => fresh (clean M ℓ) u (routeStep q E c0 a
      (phaseStep q p (routeStep q E c0 a z)))) =
    fresh (clean M ℓ) (fun z =>
      u (onHashPair (p (scanRoute E c0 (a.addr z.2.2.2) z.2.2.1.1.1)) z)) := by
  funext ⟨j,y,r,d,w⟩
  simp only [fresh, routeStep, phaseStep, onHashPair, Equiv.coe_fn_mk, hp, routeScan_correct,
    toggle_twice, scanRoute_eq]
  by_cases hj : j = clean M ℓ
  · subst j
    simp [clean]
  · simp only [ite_eq_right hj]

variable [Fintype W] [Fintype M]

theorem exec_preD (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n) (a : Probe C (Option (Bits n)) W)
    (u : Vec (Core M W ℓ n q)) :
    execute (expand (.preD a)) (pulse q m0 E c0 g H) (fresh (clean M ℓ) u) =
      fresh (clean M ℓ) (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.preD a)) u) :=
  exec_phase q E c0 a (beforeD a) (fun b v => a.fixed (b.map (fun _ => v.1)) v.2) u

theorem exec_callD (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n) (a : Probe C (Option (Bits n)) W)
    (u : Vec (Core M W ℓ n q)) :
    execute (expand (.callD a)) (pulse q m0 E c0 g H) (fresh (clean M ℓ) u) =
      fresh (clean M ℓ) (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.callD a)) u) :=
  exec_phase q E c0 a (queryD _ (bitsXor n) m0 H) (fun _ _ => rfl) u

theorem exec_postD (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n) (a : Probe C (Option (Bits n)) W)
    (u : Vec (Core M W ℓ n q)) :
    execute (expand (.postD a)) (pulse q m0 E c0 g H) (fresh (clean M ℓ) u) =
      fresh (clean M ℓ) (xorGate _ (bitsXor n) _ (bitsXor ℓ) g H (lower q m0 E c0 (.postD a)) u) := by
  have hp : ∀ (b : Option M) (v : Bits n × W),
      a.addr (afterD (bitsZero n) a b v).2 = a.addr v.2 := by
    intro b v
    change a.addr ((a.act (b.map (fun _ => v.1))).symm
      (a.act (b.map (fun _ => bitsZero n)) v.2)) = _
    rw [a.fixed_symm, a.fixed]
  refine (exec_phase q E c0 a (afterD (bitsZero n) a) hp u).trans ?_
  apply congrArg (fresh (clean M ℓ))
  funext ⟨y,r,d,w⟩
  exact congrArg u (scanHashAfter_apply q (bitsZero n) m0 E c0 a y r d w).symm

end FO.Poly
