import UniformTariff
import UniformLocalInverse
import MonitorAssembly

/-! A reverse block uses precisely the same encodings, port layouts,
and number of elementary operations as the source block. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}

def Op.dagger : Op p w → Op p w
  | .localGate g => .localGate g.dagger
  | .tap j i => .tap j i
  | .drive s j i => .drive s j i
  | .shared => .shared
  | .privateHash => .privateHash

theorem Op.dagger_cost (q : ℕ) (a : Op p w) :
    a.dagger.physical q = a.physical q := by
  cases a with
  | localGate g => exact (g.dagger_price _).1
  | shared | privateHash | tap | drive => rfl

theorem Op.dagger_run (a : Op p w) (h : Tape p) (T : Table p) :
    Assembly.gate h T a.dagger.lower = (Assembly.gate h T a.lower).symm := by
  cases a with
  | localGate g => exact g.run_dagger
  | tap j i =>
    change ReplyPin.atWork j i = (ReplyPin.atWork j i).symm
    simp only [ReplyPin.atWork,Local.toggleGate,LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  | drive s j i =>
    change ReplyPin.atPort s j i = (ReplyPin.atPort s j i).symm
    simp only [ReplyPin.atPort,LinearIsometryEquiv.piLpCongrLeft_symm]
    rfl
  | shared =>
    change (expand p w).run T = ((expand p w).run T).symm
    apply LinearIsometryEquiv.ext
    intro v
    apply ((expand p w).run T).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext ⟨⟨⟨a,b⟩,d⟩,z⟩
    rw [expand_apply,expand_apply,QROM.wordXor_cancel]
  | privateHash =>
    let u := xorGate (viewH p w) (privateCode p) h
    change u = u.symm
    apply LinearIsometryEquiv.ext
    intro v
    apply u.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext i
    obtain ⟨⟨a,b,r⟩,rfl⟩ := (viewH p w).symm.surjective i
    unfold u
    rw [Program.xor_apply,Program.xor_apply,QROM.wordXor_cancel]

def daggerBlock (ops : List (Op p w)) := ops.reverse.map Op.dagger

theorem dagger_cost (q : ℕ) (ops : List (Op p w)) :
    blockPhysical q (daggerBlock ops) = blockPhysical q ops := by
  simp [blockPhysical,daggerBlock,List.map_reverse,Function.comp_def,Op.dagger_cost]

private theorem run_append (xs ys : List (Op p w)) (h : Tape p) (T : Table p) :
    Assembly.gate h T (block (xs ++ ys)) =
      (Assembly.gate h T (block xs)).trans (Assembly.gate h T (block ys)) := by
  induction xs with
  | nil =>
    ext v i
    rfl
  | cons x xs ih =>
    change (Assembly.gate h T x.lower).trans (Assembly.gate h T (block (xs ++ ys))) = _
    rw [ih]
    ext v i
    rfl

theorem dagger_run (ops : List (Op p w)) (h : Tape p) (T : Table p) :
    Assembly.gate h T (block (daggerBlock ops)) = (Assembly.gate h T (block ops)).symm := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    rw [daggerBlock,List.reverse_cons,List.map_append,List.map_singleton,run_append]
    change (Assembly.gate h T (block (daggerBlock ops))).trans
      ((Assembly.gate h T a.dagger.lower).trans (LinearIsometryEquiv.refl ℂ _)) =
      ((Assembly.gate h T a.lower).trans (Assembly.gate h T (block ops))).symm
    rw [ih,a.dagger_run,LinearIsometryEquiv.symm_trans]
    ext v i
    rfl

end
end Frodo.Security.SeedOnly.UniformGate
