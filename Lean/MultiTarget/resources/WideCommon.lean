import WideFrame

/-! Initialization, forward and inverse sparse subprograms on a single
register with a reserved detector suffix. -/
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

namespace Common
open QuantumChallengeCell QuantumSparseStorage.SlotGates Physical
open BitSparse.Packed (Step reserveSize meaning)
variable [LinearOrder (Derive p)] (cx : Address (Derive p) (addressWidth p))
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ} (c : Coins p t) (T : Table p)

def layout := Extend.lift (unique l) (BitSparse.frame cx w q k le)

def boot (p : Profile) (n l : ℕ) (h : Tape p) (T : Table p) : Unitary (Space p n l) :=
  QuantumChallengeCell.act fun _ => gate h T (block (start ([] : List (Op p n))))

def blank (p : Profile) (n l : ℕ) : Space p n l :=
  (fun _ => false,initial p _)

theorem boot_entry (h : Tape p) (n : ℕ) :
    prepared (boot p n l h T) (blank p n l) = Loader.vector (embed l (initial p n)) := by
  have eq := start_ok h T ([] : List (Op p n)) (initial p n) rfl (by rfl)
  ext ⟨r,x⟩
  rw [boot,reserve_entry,blank,eq]
  by_cases e : r = (fun _ => false)
  · subst r
    simp [embed,Loader.vector]
  · simp [embed,Loader.vector,e,Ne.symm e]

theorem begin_ok (h : Tape p) :
    prepared (boot p (BitSparse.width p w q k+1) l h T) (blank p _ l) =
      Loader.vector ((layout cx w q k l le).label
        (Prep.start (emptyEntry p w) (Classical.arbitrary (Field p),Source.blank p w false,fun _ => none) d)) := by
  rw [boot_entry]
  simp only [layout,Extend.lift,Function.comp_apply,BitSparse.frame]
  erw [Physical.start_blank]
  rfl

def execute (s : Step p w d) :=
  (WidePort.Sparse.program cx w q k le c s).reserve (Bits (l+1))

theorem passive (s : Step p w d) :
    (execute cx w q k l le c s).queries = (WidePort.Sparse.program cx w q k le c s).queries ∧
    (execute cx w q k l le c s).locals = (WidePort.Sparse.program cx w q k le c s).locals :=
  ⟨Shared.Circuit.reserve_queries _ _,Shared.Circuit.reserve_locals _ _⟩

theorem reserve_scalar (s : Step p w d)
    (C : Shared.Circuit p (WidePort.Full.Target p (BitSparse.width p w q (reserveSize p w q k)+1))) (x : Label p w d)
    (y : Label p w d)
    (ok : let L := WidePort.Sparse.layout cx w q k le
          C.run T (L.pack (EuclideanSpace.single x 1)) (L.label y) =
            meaning w (PrivateCoins.eval c) T s (EuclideanSpace.single x 1) y) :
    let E := layout cx w q (reserveSize p w q k) l le
    ((C.reserve (Bits (l+1))).run T) (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      meaning w (PrivateCoins.eval c) T s (EuclideanSpace.single x 1) y := by
  intro E
  rw [E.single,Shared.Circuit.reserve_run]
  let L := WidePort.Sparse.layout cx w q k le
  have eq := ok
  change (C.run T) (L.pack (EuclideanSpace.single x 1)) (L.label y) = _ at eq
  rw [L.single] at eq
  refine Eq.trans ?_ eq
  have e := reserve_entry (E.label x) (E.label y) (C.run T)
  rw [ite_eq_left (show (E.label x).1 = (E.label y).1 from rfl)] at e
  let V := C.run T
  refine Eq.trans ?_ (e.trans ?_)
  · apply congrArg (fun z => QuantumChallengeCell.act (fun _ : Bits (l+1) => V) z (E.label y))
    ext i
    simp
  · change prepared V (L.label x) (L.label y) = _
    apply congrArg (fun z => V z (L.label y))
    ext i
    simp

theorem scalar (s : Step p w d) (x : Label p w d) (hx : Physical.cost p w d x ≤ 2*(q+q) + 1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ 2*(q+q) + 1) :
    let E := layout cx w q (reserveSize p w q k) l le
    ((execute cx w q k l le c s).run T) (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      meaning w (PrivateCoins.eval c) T s (EuclideanSpace.single x 1) y :=
  reserve_scalar cx w q k l le c T s _ x y (WidePort.Sparse.scalar cx w q k le c T s x hx y hy)

theorem adjoint (s : Step p w d) (x : Label p w d) (hx : Physical.cost p w d x ≤ 2*(q+q)+1)
    (y : Label p w d) (hy : Physical.cost p w d y ≤ 2*(q+q)+1) :
    let E := layout cx w q (reserveSize p w q k) l le
    ((execute cx w q k l le c s).run T).symm (E.pack (EuclideanSpace.single x 1)) (E.label y) =
      (meaning w (PrivateCoins.eval c) T s).symm (EuclideanSpace.single x 1) y := by
  intro E
  have eq := scalar cx w q k l le c T s y hy x hx
  change ((execute cx w q k l le c s).run T) (E.pack (EuclideanSpace.single y 1)) (E.label x) = _ at eq
  rw [E.single] at eq
  rw [E.single,WidePort.Sparse.inverse_entry,WidePort.Sparse.inverse_entry,eq]

end Common

end
end Frodo.Security.SeedOnly.UniformGate.Wide
