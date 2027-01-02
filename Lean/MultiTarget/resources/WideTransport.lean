import WideGate
import WideBoot

/-! The translation acts on the same register for the boot, every
adaptive pass and every test, including the final readout. Off-image
amplitudes are excluded by unitarity. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Routed
def pieces (b : Pieces p w) : Pieces p (span p (w+1)) where
  start := start b.start
  step a j := emit (b.step a j)
  read i := emit (b.read i)
  out i := pin p _ (b.out i)

structure LocalBody (b : Pieces p w) : Prop where
  step : ∀ a j, IsLocal (b.step a j)
  read : ∀ i, IsLocal (b.read i)

variable (h : Tape p) (T : Table p)
def Returned (xs : List (Op p n)) : Prop :=
  ∃ x : Register p n, x.1 = (initial p n).1 ∧ prepared (gate h T (block xs)) (initial p n) = Loader.vector x

theorem returned_launch (w : ℕ) : Returned h T (Joint.launch p w) :=
  ⟨Detect.extend (Fetch.view p (MatrixOracle.slots p) w
    (Fetch.saved (MatrixOracle.index p) h T,initial p (w+1))),rfl,
    Fetch.begin_ok (MatrixOracle.index p) h T w⟩

section
variable {I J M H Y : Type} [Fintype I] [Fintype Y] [Nonempty Y]
    {msg : H → J → M} {wt : I → ℕ} {B : ℕ}
    (e : Layout (SparseDB.recordWeight wt Y n) B (Register p (w+1)))
    {m : J → M} {t : Control.Tree I J M Y H msg} {ψ : State I}
    {z : Y} (b : Pieces p w)

theorem boot_lift (v : State (Control.Space I Y n))
    (ret : Returned h T b.start)
    (ok : prepared (gate h T (block b.start)) (initial p _) = e.pack v) :
    prepared (gate h T (block (pieces b).start)) (initial p _) =
      (Extend.lift injective e).pack v := by
  obtain ⟨x,blank,out⟩ := ret
  erw [start_ok h T b.start x blank out]
  ext y
  by_cases mem : ∃ i, store i = y
  · obtain ⟨i,rfl⟩ := mem
    rw [Extend.lift_at,← ok,out]
    simp [Loader.vector,injective.eq_iff]
  · rw [Extend.lift_off injective e v y mem]
    simp [Loader.vector,show y ≠ store x from fun a => mem ⟨x,a.symm⟩]

theorem elementary (ok : Elementary e h T m t ψ b q d z)
    (lc : LocalBody b) (ret : Returned h T b.start) :
    Elementary (Extend.lift injective e) h T m t ψ (pieces b) q d z := by
  refine ⟨boot_lift h T e b _ ret ok.start,?_,?_⟩
  · intro a ha j hj i hi
    have q0 := ok.column a ha j hj i hi
    erw [Layout.single] at q0
    erw [Layout.single]
    exact Extend.start injective e (along h T _ (lc.step a j)) (e.label i) _ q0
  · intro i x hx y hy
    let U := gate h T (block (b.read (i.map Fin.val)))
    let V := gate h T (block (emit (b.read (i.map Fin.val))))
    have eq : ∀ r, prepared V (store (e.label x)) (store r) = prepared U (e.label x) r :=
      along h T _ (lc.read _) _ _ (fun j => by simp [injective.eq_iff])
    change prepared V (store (e.label x)) y ≠ 0 at hy
    obtain ⟨r,rfl⟩ : ∃ r, store r = y := Classical.byContradiction fun hn =>
      hy (no_escape _ injective _ _ eq (by simp [prepared]) y hn)
    rw [eq] at hy
    exact (probe r _).trans (ok.read i x hx r hy)

end

end
end Frodo.Security.SeedOnly.UniformGate.Wide
