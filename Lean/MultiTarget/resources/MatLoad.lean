import MatLoadCore
import UniformBasis
import UniformPorts

/-! Exhaustive initialization in the unrestricted assembly model.
This reads every expansion and private hash row. The cost and storage
are exponential in address width. No oracle table is a circuit literal. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open PrivateCoins Assembly RewindAmplify
open GHS25.Selector GHSFrodo
namespace Loader
variable {X I K : Type} [Fintype I] {b : ℕ}
open QROM

def gather (step : X → Program p I) : List X → Program p I
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | a :: xs => .seq (gather step xs) (step a)

theorem calls (step : X → Program p I) (xs : List X) (k : ℕ)
    (h : ∀ x, (step x).calls = k) :
    (gather step xs).calls = xs.length * k := by
  induction xs with
  | nil => simp [gather,Program.calls]
  | cons x xs ih => rw [gather, Program.calls, h, ih, List.length_cons, Nat.succ_mul]

theorem gather_ok [DecidableEq X] (e : I ≃ Bank X b × K)
    (f : X → Word b) (k : K) (h : Tape p) (T : Table p)
    (step : X → Program p I)
    (ok : ∀ x ψ a y z, Assembly.gate h T (step x) ψ ((port e x).symm (a,y,z)) =
      ψ ((port e x).symm (a,wordXor y (f a),z)))
    (xs : List X) (nodup : xs.Nodup) :
    Assembly.gate h T (gather step xs) (vector (e.symm (rows f ∅,k))) =
      vector (e.symm (rows f xs.toFinset,k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at nodup
    change Assembly.gate h T (step x) (Assembly.gate h T (gather step xs) _) = _
    rw [ih nodup.2,List.toFinset_cons]
    exact read_one e f _ _ (by simpa using nodup.1) _ _ (ok x)

def blank (X : Type) (b : ℕ) : Bank X b := fun x => (x,fun _ => false)
def bank (f : X → Word b) : Bank X b := fun x => (x,f x)

theorem all_ok [Fintype X] [DecidableEq X] (e : I ≃ Bank X b × K)
    (f : X → Word b) (k : K) (h : Tape p) (T : Table p)
    (step : X → Program p I)
    (ok : ∀ x ψ a y z, Assembly.gate h T (step x) ψ ((port e x).symm (a,y,z)) =
      ψ ((port e x).symm (a,wordXor y (f a),z))) :
    Assembly.gate h T (gather step Finset.univ.toList) (vector (e.symm (blank _ _,k))) =
      vector (e.symm (bank f,k)) := by
  have r := gather_ok e f k h T step ok _ Finset.univ.nodup_toList
  have bot : rows f ∅ = blank X b := by ext <;> simp [rows,blank]
  have top : rows f Finset.univ = bank f := by ext <;> simp [rows,bank]
  rwa [Finset.toList_toFinset,bot,top] at r

abbrev Mem (p : Profile) :=
  Bank (Shared.Address p) (rowBits p) × Bank (Figure5QuantumCPA.Addr p) (p.secBytes*8)

def init (p : Profile) : Mem p := (blank _ _,blank _ _)
def loaded (h : Tape p) (T : Table p) : Mem p :=
  (bank (fun a => publicCode p (Shared.read T a)),bank (fun a => privateCode p (h a)))

def encoded (p : Profile) : Tape p × Table p ↪ Mem p where
  toFun x := loaded x.1 x.2
  inj' := by
    rintro ⟨h,T⟩ ⟨k,U⟩ eq
    apply Prod.ext
    · funext a
      exact (privateCode p).injective (congrArg (fun z => (z.2 a).2) eq)
    · have he (a : Shared.Address p) : Shared.read T a = Shared.read U a :=
        (publicCode p).injective (congrArg (fun z => (z.1 a).2) eq)
      funext t s
      cases t
      · exact Sum.inl.inj (he (.inl s))
      · exact Sum.inr.inj (he (.inr s))

def unpack (p : Profile) : Mem p → Tape p × Table p :=
  letI : Nonempty (Tape p × Table p) :=
    ⟨fun _ => Vector.replicate _ 0,fun _ _ => Vector.replicate _ 0⟩
  Function.invFun (encoded p)

@[simp] theorem unpack_loaded (h : Tape p) (T : Table p) :
    unpack p (loaded h T) = (h,T) :=
  Function.leftInverse_invFun (encoded p).injective (h,T)

variable [Fintype K]

def viewT (p : Profile) (K : Type) :
    Mem p × K ≃ Bank (Shared.Address p) (rowBits p) × (Bank (Figure5QuantumCPA.Addr p) (p.secBytes*8) × K) :=
  Equiv.prodAssoc _ _ _

def viewH (p : Profile) (K : Type) :
    Mem p × K ≃ Bank (Figure5QuantumCPA.Addr p) (p.secBytes*8) × (Bank (Shared.Address p) (rowBits p) × K) :=
  ((Equiv.prodComm _ _).prodCongr (Equiv.refl K)).trans (Equiv.prodAssoc _ _ _)

def publicRow (p : Profile) (K : Type) [Fintype K] (a : Shared.Address p) : Program p (Mem p × K) :=
  .block (.lookup (port (viewT p K) a) (publicCode p))

def privateRow (p : Profile) (K : Type) [Fintype K] (a : Figure5QuantumCPA.Addr p) :
    Program p (Mem p × K) :=
  .lookup (port (viewH p K) a) (privateCode p)

def load (p : Profile) (K : Type) [Fintype K] : Program p (Mem p × K) :=
  .seq (gather (publicRow p K) Finset.univ.toList) (gather (privateRow p K) Finset.univ.toList)

theorem load_calls (p : Profile) (K : Type) [Fintype K] :
    (load p K).calls = Fintype.card (Figure5QuantumCPA.Addr p) := by
  rw [load,Program.calls,calls _ _ 0 (fun _ => rfl),calls _ _ 1 (fun _ => rfl)]
  simp

theorem load_ok (h : Tape p) (T : Table p) (k : K) :
    Assembly.gate h T (load p K) (vector (init p,k)) = vector (loaded h T,k) := by
  let f := fun a => publicCode p (Shared.read T a)
  let g := fun a => privateCode p (h a)
  have one := all_ok (viewT p K) f (blank _ _,k) h T (publicRow p K)
    (fun a ψ => Shared.query_apply (port (viewT p K) a) (publicCode p) T ψ)
  have two := all_ok (viewH p K) g (bank f,k) h T (privateRow p K) (by
    intro x ψ a y z
    let e := port (viewH p K) x
    let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    have eq : D (xorGate e (privateCode p) h ψ) =
        Reprogram.controlled (fun _ _ v => privateCode p v) h (D ψ) := by
      simp only [D,xorGate, Multiplex.relabel, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (fun v : State (QROM.Basis _ _ _) => v (a,y,z)) eq)
  exact (congrArg (Assembly.gate h T (gather (privateRow p K) Finset.univ.toList)) one).trans two

end Loader
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
