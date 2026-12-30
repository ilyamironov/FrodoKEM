import PhysSetupRead

/-! A single transform, followed by one decapsulation and a bit test,
separates two implementations if their encryption fibers differ at
the queried row and one implementation never produces the target. -/
namespace Frodo.Security.SeedOnly.Assembly.Decision
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence QuantumPuncture
open Rewind Rewind.ReplyLayer Transport
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000
set_option pp.maxSteps 600

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "X" => D × M × S
local notation "I" => Z × QuantumChallengeCell.DB (D × M × S) R
local notation "A" => Code u c D M S R C M Z
attribute [local instance 2000] Classical.typeDecidableEq

open QuantumExtract

section
variable (V : Transport.View u c D M S R C)
  (i : Fin u) (ct : C) (s : S)

theorem select_miss (miss : ∀ m r, V.enc (V.pk i) m r ≠ ct) (w : I) :
    Transport.select V i ct s w = none := by
  have all (x : X) : fibers V.enc (V.pk i) ct s x = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    simp only [fibers,QuantumExtract.fiber,Finset.mem_filter,Prod.mk.injEq] at hr
    exact miss x.2.1 r (by rw [←hr.2.2.1]; exact hr.2.1)
  have never (x : X) : inFiber (fibers V.enc (V.pk i) ct s x) (w.2 x) = false := by
    rw [all]
    cases (w.2 x) <;> simp [inFiber]
  simp [Transport.select,extraction,never,QuantumExtract.first]

theorem select_hit (m : M) (r : R) (hit : V.enc (V.pk i) m r = ct) (w : Z) :
    Transport.select V i ct s (w,singleRow (V.pk i,m,s) r) = some (V.pk i,m,s) := by
  unfold Transport.select extraction
  refine Eq.trans (b := QuantumExtract.first {(V.pk i,m,s)}) (congrArg QuantumExtract.first ?_) ?_
  · ext x
    simp only [Finset.mem_filter,Finset.mem_univ,Finset.mem_singleton,true_and]
    by_cases hx : x=(V.pk i,m,s)
    · subst x; simp [singleRow_self,inFiber,fibers,QuantumExtract.fiber,hit]
    · have h : singleRow (V.pk i,m,s) r x = none := singleRow_off _ _ _ hx
      simp [h,hx,inFiber]
  · simp [QuantumExtract.first]

def post (p : Port X (R × M) Z) (f : Port (C × S × M) M Z) (ψ : State Z) : State I :=
  Ports.work (fixedQuery f V.tables.final)
    (Frame.gRead (seedPort V.tables.pre p) (QuantumChallengeCell.emptyInit ψ))

def projection (φ : State I) (x : Option X) :=
  Control.cut (fun w : I => (Sum.inr (Transport.select V i ct s w) : Z ⊕ Option X)) (.inr x) φ

end
variable (V : Transport.View u c D M S R C)
    (p : Port (D × M × S) (R × M) Z) (f : Port (C × S × M) M Z)
    (i : Fin u) (ct : C) (s : S) (a : Option M → Code u c D M S R C M Z)
    (ψ : State Z) (z : Z) (read : Z → Bool) (test : M → Bool)
    (stable : ∀ y w, f.address (p.write y w) = f.address w)
    (off : ∀ w, w ≠ z → ψ w = 0) (blank : read z = false)
    (pr : ∀ y w, read (p.write y w) = read w)
    (fr : ∀ y w, read (f.write y w) = read w)
    (tail : ∀ k (φ : State (Z × QuantumChallengeCell.DB (D × M × S) R)),
      (∀ w d, read w = true → φ (w,d) = 0) →
      value (Transport.realize V (a (some k)) []) φ = if test k then ‖φ‖ ^ 2 else 0)
    (no : test (V.tables.final (ct,s,V.tables.fallback i)) = false)


include stable off blank pr fr tail in
theorem first_score :
    value (Transport.realize V (.pair p (.final f (.decap i ct s a))) [])
      (QuantumChallengeCell.emptyInit ψ) =
    ∑ x : Option X, if test (response V.tables V.pk i ct s x) then
      ‖projection V i ct s (post V p f ψ) x‖ ^ 2 else 0 := by
  have legal : ¬ Plan.forbidden false V.pk (issued V []) i ct s := by
    simp [Plan.forbidden,issued]
  rw [Transport.realize,dite_eq_left stable,value]
  change value (Transport.realize V (.decap i ct s a) []) (post V p f ψ) = _
  rw [Transport.realize,ite_eq_right legal,value,Fintype.sum_sum_type]
  simp only [value, QROM.acceptMass, Finset.sum_empty,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro x _
  apply tail
  intro w d hw
  have g : post V p f ψ (w,d) = 0 := by
    apply work_off _ _ _ read fr _ _ _ hw
    apply gRead_off _ _ read
    · exact fun y w' => pr _ w'
    · intro w' e
      exact off _ (by rintro rfl; simp [blank] at e)
  simp [Control.cut,g]
include stable off blank pr fr tail no

theorem first_miss (miss : ∀ m r, V.enc (V.pk i) m r ≠ ct) :
    value (Transport.realize V (.pair p (.final f (.decap i ct s a))) [])
      (QuantumChallengeCell.emptyInit ψ) = 0 := by
  rw [first_score V p f i ct s a ψ z read test stable off blank pr fr tail]
  apply Finset.sum_eq_zero
  rintro (_|x) _
  · simp [response,no]
  · have h : projection V i ct s (post V p f ψ) (some x) = 0 := by
      ext w
      simp [projection,Control.cut,select_miss V i ct s miss]
    simp [h]

theorem first_hit [Nontrivial R] (hz : ψ z ≠ 0)
    (inj : Function.Injective fun r => p.write (r,V.tables.pre (p.address z)) z)
    (m : M) (r : R) (addr : p.address z = (V.pk i,m,s))
    (yes : test (V.tables.final (ct,s,V.tables.pre (V.pk i,m,s))) = true)
    (hit : V.enc (V.pk i) m r = ct) :
    0 < value (Transport.realize V (.pair p (.final f (.decap i ct s a))) [])
      (QuantumChallengeCell.emptyInit ψ) := by
  rw [first_score V p f i ct s a ψ z read test stable off blank pr fr tail]
  obtain ⟨w,hw⟩ := gRead_first (seedPort V.tables.pre p) ψ z hz off inj r
  obtain ⟨w',hw'⟩ := work_hit f V.tables.final _ w _ hw
  change post V p f ψ (w',singleRow (p.address z) r) ≠ 0 at hw'
  rw [addr] at hw'
  apply Finset.sum_pos'
  · intro x _; split <;> positivity
  · refine ⟨some (V.pk i,m,s),Finset.mem_univ _,?_⟩
    have testok : test (response V.tables V.pk i ct s (some (V.pk i,m,s))) = true := yes
    rw [ite_eq_left testok]
    apply pow_pos
    apply norm_pos_iff.mpr
    intro eq
    have bad := congrArg (fun v : State I => v (w',singleRow (V.pk i,m,s) r)) eq
    apply hw'
    simpa [projection,Control.cut,select_hit V i ct s m r hit] using bad
end
end Frodo.Security.SeedOnly.Assembly.Decision
