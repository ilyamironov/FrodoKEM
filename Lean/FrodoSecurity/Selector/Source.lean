import Selector.Final
import Selector.Concrete
import Selector.ActualFrodo
import Selector.ForkG

/-!
# From logical instructions and public output probabilities to IND-CCA

The data furnished here precede the cache compilation. The two public
probability identities concern only an individual output index, with no
secret weight. The Frodo encoder, decoder, failure event and sampling
law identify all the remaining quantities.
-/
namespace Frodo.Security.GHSFrodo
open QuantumPuncture.Rewind GHS5 GHS25.Selector
open scoped Classical
noncomputable section

section Plans
variable {I R V J M H : Type} [Fintype H] [Fintype V] [Fintype R] [Nonempty R]

/-- The circuit starts with an empty G database. No cache wires or
compiled expansion-query bound occur in this specification. -/
def LogicalPlan (P : Budget.Table I R V → Public.Plan H J M) (m : J → M)
    (qXOF g : ℕ) : Prop :=
  ∃ (X Z : Type) (_ : LinearOrder X) (_ : Fintype X) (_ : Fintype Z)
    (U : Budget.Table I R V → Multiplex.Unitary (Z × Cache.DB X R))
    (z : Z) (B : Finset (Z × Cache.DB X R)) (x y : ℕ),
    Cache.Logical I X R V U x y ∧ x ≤ qXOF ∧ y ≤ g ∧
      ∀ T, Reprogram.iteration (P T) m 0 =
        QROM.acceptMass B (RewindAmplify.prepared (U T) (z,fun _ => none))

theorem LogicalPlan.counted {P : Budget.Table I R V → Public.Plan H J M}
    {m : J → M} {qXOF g : ℕ} (h : LogicalPlan P m qXOF g) :
    CountedPlan P m qXOF g := by
  obtain ⟨X,Z,ord,fx,fz,U,z,B,x,y,src,hx,hy,eq⟩ := h
  exact CountedPlan.of_logical src hx hy z B eq

set_option warn.classDefReducibility false in
attribute [local instance 2000] Classical.typeDecidableEq

variable {Z PK S C K : Type} [Fintype Z] [Fintype J] [Fintype PK]
  [Fintype M] [Nonempty M] [Fintype S] [Nonempty S]
  [Fintype C] [Fintype K] [Nonempty K] [LinearOrder (PK × M × S)]

def LogicalMonitor (enc : Budget.Table I R V → Public.Encrypt PK M R C)
    (E : ∀ T, Online.Adversary Z J S K (enc T)) (qXOF g : ℕ) : Prop :=
  ∀ pk m ct s w, LogicalPlan (fun T => (E T).serial.simulation pk s w ct) m qXOF g

theorem LogicalMonitor.counted
    {enc : Budget.Table I R V → Public.Encrypt PK M R C}
    {E : ∀ T, Online.Adversary Z J S K (enc T)} {qXOF g : ℕ}
    (h : LogicalMonitor enc E qXOF g) :
    CountedMonitor enc E qXOF g :=
  fun pk m ct s w => (h pk m ct s w).counted
end Plans

open Frodo.Algebraic PKE
open DeferredSampling (mean)
open Shift.Frodo (encBlock decBlock keyTapes)
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

variable {d n u c bits grid : ℕ} [NeZero u] [NeZero c] {W I R S K Z Ω H : Type}
  [Fintype W] [Nonempty W] [Fintype I] [Nonempty I] [Fintype R] [Nonempty R]
  [Fintype S] [Nonempty S] [Fintype K] [Nonempty K] [Fintype Z] [Nonempty Z]
  [Fintype Ω] [Fintype H] {B δ₁ e : ℝ} {χ : Shift.Law (Residue d)}

local notation "Msg" => Shift.Frodo.Block (ZMod (2^bits))

/-- Standard Frodo messages with one public selector prefix and a logical
monitor before cache compilation. The prefix has at most qXOF direct
lookups. Across its forward and reverse traversals, the monitor has at
most 2*qXOF direct lookups and 2*g compressed G reads. -/
theorem seeded_frodo_selector (sample : W → Residue d)
    [LinearOrder (Design d n × Msg × S)]
    (A : Table W I R n → GHS5.Adversary u c (Design d n) Msg R (Body d n) S K Z)
    (g h D : ℕ) (cap : ∀ T, (A T).Bounded g h D)
    (fit : u*c ≤ Fintype.card Msg * Fintype.card S) (large : 4 ≤ Fintype.card R)
    (p : ℝ) (bound : ∀ x, (((PMF.uniformOfFintype W).map sample) x).toReal ≤ p)
    (z : R) (qXOF : ℕ)
    (model : SeedPrefix.Model Ω (Fin u) I R (Cell W n) H qXOF B δ₁)
    (word : ∀ x, (Shift.Law.uniform W).avg (fun a => if sample a = x then 1 else 0) = χ.mass x)
    (hf : model.failure = Shift.Frodo.failure sample bits)
    (reported : ∀ (T : Table W I R n) (k : Fin u → I) (i : Fin u),
      Seed.E model.μ (fun w => SeedPrefix.choose model w (fun j => T (.inl (k j)))
        (fun a => T (.inl a)) (fun r => T (.inr r)) i) =
      SeedPrefix.publicOutput sample (encBlock d bits) A z g T k i)
    (Q : Shift.Frodo.Rule (Fin u) d n)
    (F : Shift.Frodo.Certificate χ (Fintype.card (Fin u)) bits grid)
    (publicLaw : ∀ v i, SeedPrefix.mass model v i =
      ((Shift.Law.uniform (Shift.Frodo.Design (Residue d) n)).iid (Fin u)).avg
        (fun A' => Q.choose A' ((Q.experiment χ).columns A'
          (SeedPrefix.tapes (keyTapes sample) v)) i))
    (plain : Shift.Frodo.columnGap χ (Q.experiment χ).test ≤ e)
    (shifted : ∀ j ∈ F.active, Shift.Frodo.columnGap χ
      ((Q.experiment χ).shiftedTest ((F.shifts j).iid (Fin (n+n)))) ≤ e) :
    let δ := SeedPrefix.price u (Fintype.card I) (Fintype.card R) qXOF B δ₁ e
      (F.estimate n).delta
    let P := fun T : Table W I R n => shortScheme sample (encBlock d bits) (decBlock d bits) T
    let keys := fun T : Table W I R n => shortKeys sample T u
    let ε : ℝ := 1 / Fintype.card R
    let ps := familySchedule A g h D
    let E := fun T => Compile.online (P T).enc (A T).screen.toCPA ps
    ∀ (L : ℕ) (pos : 0 < L) (_ : 4*(g+h+D) ≤ L^2)
      (_ : LogicalMonitor (fun T => (P T).enc) E (2*qXOF) (2*g)) (amp : Bool),
      mean (fun T => cca (P T) (keys T) z (A T) false) ≤
        seedPrice sample (encBlock d bits) (fun T => (P T).enc) E (g+h+D) L pos amp (2*(qXOF + 2*g)) +
        failurePrice g D δ ε (tau u c S) + jointPrice ε g D (tau u c S) +
        ((u.choose 2 : ℝ) / Fintype.card (Mat d n n)) / 2 +
        (u * ((Fintype.card R).choose 2 : ℝ) * p^(8*(n+8))) / 2 := by
  intro δ P keys ε ps E L pos size source amp
  exact seeded_selector_bound sample (encBlock d bits) (decBlock d bits)
    A g h D cap fit large p bound z qXOF model
    (SeedPrefix.Actual.frodo model sample F.width.le A z g hf reported)
    Q F (SeedPrefix.Public.frodo model Q word F.symm hf publicLaw)
    plain shifted L pos size source.counted amp

end
end Frodo.Security.GHSFrodo
