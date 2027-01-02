import FreeFamily
import FreeDetect
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]

open FreeDetect
open SynthField.Response
open Figure5LimitedEncoding (bits)

abbrev Bank (p : Profile) (u : ℕ) := Fin u → Buf p
def blank (p : Profile) (u : ℕ) : Bank p u := fun _ _ => false
variable {u c : ℕ} (z : Packet p u c)

def digest (h : Tape p) : Bank p u := fun i => privateCode p (h (.inl (z.1.keys i)))

theorem digest_eq (h : Tape p) (i : Fin u) :
    WidePort.specification h (digestAddress z i) = digest z h i := by
  rw [digestAddress,fetched,WidePort.specification,(privateAddr p).injective.extend_apply]
  rfl

def toggle (i : Fin u) (b : Buf p) (x : Bank p u × I) : Bank p u × I :=
  ((fun j => if j = i then QROM.wordXor (x.1 j) b else x.1 j),x.2)

theorem toggle_twice (i : Fin u) (b : Buf p) : Function.Involutive (toggle (I:=I) i b) := by
  intro x
  refine Prod.ext ?_ rfl
  funext j
  by_cases hj : j = i <;> simp [toggle,hj,QROM.wordXor_cancel]

def update (i : Fin u) (b : Buf p) : Unitary (Bank p u × I) :=
  SynthScan.invert (toggle i b) (toggle_twice i b)

def load (I : Type) [Fintype I] (i : Fin u) : Program p (Port p × Bank p u × I) :=
  FreeDetect.read (fun _ => digestAddress z i) (update i)

theorem load_ok (i : Fin u) (h : Tape p) (T : Table p) :
    Along (FreeDetect.ext p) (update (I:=I) i (digest z h i)) (gate h T (load z I i)) := by
  refine read_along _ _ _ _ _ ?_ ?_
  · intro ψ x
    rw [digest_eq]
  · intro b s t x eq
    exact eq _ rfl

def preload (I : Type) [Fintype I] : List (Fin u) → Program p (Port p × Bank p u × I)
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | i::is => .seq (load z I i) (preload I is)

def patch (h : Tape p) (is : List (Fin u)) (r : Bank p u) : Bank p u :=
  fun j => if j ∈ is then QROM.wordXor (r j) (digest z h j) else r j

theorem run_preload (is : List (Fin u)) (nd : is.Nodup) (h : Tape p) (T : Table p)
    (ψ : State (Port p × Bank p u × I)) (x : I) (r : Bank p u) :
    gate h T (preload z I is) ψ (clear p,r,x) = ψ (clear p,patch z h is r,x) := by
  induction is generalizing ψ with
  | nil =>
    rw [show patch z h [] r = r by funext j; simp [patch]]
    rfl
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    change gate h T (preload z I is) (gate h T (load z I i) ψ) (clear p,r,x) = _
    rw [ih hn _]
    have hp : toggle i (digest z h i) (patch z h is r,x) = (patch z h (i::is) r,x) := by
      refine Prod.ext ?_ rfl
      funext j
      by_cases hj : j = i
      · subst j; simp [toggle,patch,hi]
      · simp [toggle,patch,hj]
    exact (load_ok z i h T (WithLp.toLp 2 fun v => ψ (clear p,v)) ψ (fun _ => rfl)
      (patch z h is r,x)).trans (congrArg (fun v => ψ (clear p,v)) hp)

theorem preload_calls (I : Type) [Fintype I] (is : List (Fin u)) :
    (preload z I is).calls = is.length*2 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [preload,Program.calls,load,FreeDetect.read_calls,ih,List.length_cons,Nat.succ_mul, Nat.add_comm]

def stage (a : Program p (Port p × Bank p u × I)) :=
  let b := preload z I (List.finRange u)
  b.seq (a.seq b.inverse)

def embed (p : Profile) (u : ℕ) (x : I) := (clear p,blank p u,x)

theorem stage_ok (a : Program p (Port p × Bank p u × I)) (h : Tape p) (T : Table p)
    (V : Unitary I) (ok : Along (fun x => (clear p,digest z h,x)) V (gate h T a)) :
    Along (embed p u) V (gate h T (stage z a)) := by
  let U := gate h T (preload z I (List.finRange u))
  have get (t : State (Port p × Bank p u × I)) (x : I) :
      U t (clear p,digest z h,x) = t (embed p u x) := by
    have e : patch z h (List.finRange u) (digest z h) = blank p u := by
      funext j k; simp [patch,QROM.wordXor,blank]
    unfold U
    rw [run_preload _ _ (List.nodup_finRange _),e]
    rfl
  intro s t eq x
  let v := gate h T a (U t)
  have back := get (U.symm v) x
  rw [LinearIsometryEquiv.apply_symm_apply] at back
  exact back.symm.trans (ok s (U t) (fun i => (get t i).trans (eq i)) x)

theorem stage_calls (a : Program p (Port p × Bank p u × I)) :
    (stage z a).calls = a.calls + 4*u := by
  simp only [stage,Program.calls,preload_calls,List.length_finRange]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Free
