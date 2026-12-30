import UniformCount
import UniformSource

/-! An explicit generator for input-independent finite subroutines.
There is one state per emitted token and a final state to halt.
No transition inspects the public input or the work tape. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
namespace Printer
variable {α : Type} [Fintype α] (xs : List α)

def machine : Machine α where
  states := xs.length+1
  start := 0
  delta i _ _ := if h : i.val < xs.length then
    ⟨some ⟨i.val+1,Nat.succ_lt_succ h⟩,.stay,.stay,none,some xs[i.val]⟩
    else ⟨none,.stay,.stay,none,none⟩

private def atStep (t : UniformCircuit.Tape) (i : ℕ) (h : i ≤ xs.length) :
    Config (machine xs).states α :=
  ⟨some ⟨i,Nat.lt_succ_of_le h⟩,t,UniformCircuit.Tape.blank,(xs.take i).reverse⟩

private theorem printFrom (t : UniformCircuit.Tape) (left i : ℕ) (h : i + left = xs.length) :
    let c := (machine xs).fromConfig (left+1) (atStep xs t i (by omega))
    c.state = none ∧ c.output = xs := by
  induction left generalizing i with
  | zero =>
    simp only [Nat.add_zero] at h
    subst i
    simp [Machine.fromConfig,Machine.step,machine,atStep,Config.output]
  | succ j ih =>
    have lt : i < xs.length := by omega
    have eq : (machine xs).step (atStep xs t i lt.le) =
        atStep xs t (i+1) lt := by
      simp only [Machine.step,machine,atStep,dite_eq_left lt,List.take_succ_eq_append_getElem lt,
        UniformCircuit.Tape.blank,UniformCircuit.Tape.move,List.reverse_append,List.reverse_singleton]
      rfl
    rw [Machine.fromConfig,eq]
    exact ih _ (by omega)

theorem emits (n : ℕ) (x : List Bool) :
    (machine xs).emits n x (xs.length+1) xs := by
  exact printFrom xs (UniformCircuit.Tape.load (List.replicate n true ++ false :: x))
    xs.length 0 (Nat.zero_add _)

def fixed {X : ℕ → Type} (input : ∀ n, X n → List Bool) :
    Uniform input (fun _ _ => xs) where
  machine := machine xs
  time _ := xs.length+1
  polynomial := Poly.const _
  generates n x := emits xs n (input n x)

def family (p : Profile) (u : ℕ → ℕ) (w : ℕ) (src : List (Opcode p)) :
    Family p u (fun _ => w) where
  code _ _ := src
  uniform := fixed src _
  widthGen := fixed (List.replicate w true) _
  boundGen := fixed (List.replicate (src.length+1) true) _

def schedule (p : Profile) (u c : ℕ → ℕ) (v : ℕ) (stream : List (Token p)) :
    Schedule p u c (fun _ => v) where
  words _ _ := stream
  uniform := fixed stream _
  widthGen := fixed (List.replicate v true) _
  boundGen := fixed (List.replicate (stream.length+1) true) _

end Printer
end
end Frodo.Security.SeedOnly.UniformGate.Physical
