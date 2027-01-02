import RouteStep
import StructControlTape
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d k : ℕ}

open Physical.HeaderGate MatrixOracle.Detect
open Structural.Control (chain_cat nest all_ok compileAll tag)
local notation "exec" => Structural.Control.chain
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Switch
open Structural.Control (undo chain_undo cost cost_all compileAll_len)
variable {C : Type} {r : ℕ}

/-! Compute the guard on the existing answer wire. Only the next wire
is needed to control an arbitrary local circuit. Uncompute with the
inverse of the actual guard circuit, including all spectator wires. -/
def place (n : ℕ) : Fin (n+2) ↪ Fin (reserve n) :=
  ⟨fun i => ⟨i.val,by unfold reserve; omega⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val (reserve n)) h)⟩

def mark (e : Bool) (x : Register p n) :=
  Placement.put (place n) (fun _ => false) (tag e false x)

def signal (e : Bool) (x : Register p n) : Register p (reserve n) :=
  Physical.Suffix.append (fun _ : Fin (n+3) => false)
    (Physical.Suffix.append (fun _ : Fin 1 => e) x)

theorem mark_signal (e : Bool) (x : Register p n) : mark e x = signal e x := by
  refine Placement.put_eq _ _ _ _ rfl ?_ ?_
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change (tag e false x).2 (Structural.Control.atBit j) =
        (signal e x).2 (Fin.castAdd (n+3) (Fin.castAdd 1 j))
      simp only [Structural.Control.source,signal,Physical.Suffix.append,Physical.Suffix.low]
    · intro j
      have h : j = 0 ∨ j = 1 := by omega
      rcases h with rfl|rfl
      · change (tag e false x).2 (Structural.Control.en n) =
          (signal e x).2 (Fin.castAdd (n+3) (Fin.natAdd n (0 : Fin 1)))
        simp only [Structural.Control.enable,signal,Physical.Suffix.append,Physical.Suffix.low,
          Physical.Suffix.high]
      · change (tag e false x).2 (Structural.Control.tmp n) =
          (signal e x).2 (Fin.natAdd (n+1) (0 : Fin (n+3)))
        simp only [Structural.Control.scratch,signal,Physical.Suffix.append,Physical.Suffix.high]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i h; exact (h (Fin.castSucc i) rfl).elim
    · intro i _
      simp only [signal,Physical.Suffix.append,Physical.Suffix.high]

def controlled (xs : List (Local (Header p) n)) : Pad p n :=
  (compileAll xs).map (Placement.wire (place n))

theorem controlled_ok (e : Bool) (xs : List (Local (Header p) n)) :
    Along (signal e) (if e then exec xs else LinearIsometryEquiv.refl ℂ _) (exec (controlled xs)) := by
  rw [show signal (p:=p) (n:=n) e = mark e from funext fun x => (mark_signal e x).symm]
  exact nest (all_ok e xs) (widen (place n) (fun _ => false) _)

def guarded (test : Pad p n) (body : List (Local (Header p) n)) :=
  test ++ controlled body ++ undo test

def Marks (e : I → Register p n) (f : I → Bool) (test : Pad p n) :=
  ∀ (x : I) s, exec test s (signal (f x) (e x)) = s (extend (e x))

def Keeps (f : I → Bool) (U : Unitary I) :=
  ∀ x, f x = true → ∀ (s t : State I), (∀ y, f y = true → s y = t y) → U s x = U t x

theorem one (e : I → Register p n) (f : I → Bool) (U : Unitary I)
    (test : Pad p n) (body : List (Local (Header p) n))
    (checked : Marks e f test) (valid : Along e U (exec body)) (same : Keeps f U)
    (s : State I) (t : State (Register p (reserve n))) (h : ∀ x, t (extend (e x)) = s x) (x : I) :
    exec (guarded test body) t (extend (e x)) = if f x then U s x else s x := by
  rw [guarded,chain_cat,chain_cat,chain_undo]
  let v := exec (controlled body) (exec test t)
  change (exec test).symm v (extend (e x)) = _
  rw [←checked x,LinearIsometryEquiv.apply_symm_apply]
  let a : State (Register p n) := WithLp.toLp 2 fun y => (exec test t) (signal (f x) y)
  have eq := controlled_ok (f x) body a (exec test t) (fun _ => rfl) (e x)
  unfold v
  rw [eq]
  cases hx : f x with
  | false =>
    change a (e x) = s x
    exact (checked x t).trans (h x)
  | true =>
    let b : State I := WithLp.toLp 2 fun y => a (e y)
    change exec body a (e x) = U s x
    rw [valid b a (fun _ => rfl)]
    apply same x hx
    intro y hy
    change exec test t (signal (f x) (e y)) = s y
    rw [hx,←hy,checked,h]

end Switch
end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint
