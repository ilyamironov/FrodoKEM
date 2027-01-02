import FlatFormat

/-! A public counter locates a record bit even when the payload
    contains an arbitrarily large run of zero padding. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Routed.Joint.Switch.Focus (plan plan_size missing formulaGates)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Figure5Expansion PrivateCoins Rewind Assembly QuantumChallengeCell
open QuantumSparseStorage.SlotGates Source.Adaptive.Observation Source.Adaptive.Readout
open Physical.Suffix

namespace Match
variable {m b l : ℕ} {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {d : ℕ} {u v : ℕ → ℕ} {f : ∀ n, BitRecord.Format m (u n)} {g : ∀ n, BitRecord.Format m (v n)}

private theorem fixed_at (f : BitRecord.Format m b) (i : ℕ) :
    getFormat f (min i b) = getFormat f i := by
  by_cases h : i ≤ b
  · rw [min_eq_left h]
  rw [min_eq_right (by omega),getFormat,getFormat,dite_eq_right (by omega),dite_eq_right (by omega)]

private theorem join_at (f : BitRecord.Format m b) (g : BitRecord.Format m l) (i : ℕ) :
    getFormat (BitRecord.cat f g) i = if i < b then getFormat f i else getFormat g (i-b) := by
  by_cases h : i < b
  · rw [ite_eq_left h,getFormat,getFormat,dite_eq_left h,dite_eq_left (show i < b+l by omega)]
    change BitRecord.cat f g (Fin.castAdd l ⟨i,h⟩) = f ⟨i,h⟩
    rw [BitRecord.cat,Fin.addCases_left]
  rw [ite_eq_right h,getFormat,getFormat]
  by_cases k : i < b+l
  · rw [dite_eq_left k,dite_eq_left (show i-b < l by omega)]
    have eq : (⟨i,k⟩ : Fin (b+l)) = Fin.natAdd b (⟨i-b,by omega⟩ : Fin l) := Fin.ext (by simp;omega)
    rw [eq,BitRecord.cat,Fin.addCases_right]
  rw [dite_eq_right k,dite_eq_right (show ¬i-b < l by omega)]

structure Layout (input : ∀ n, X n → List Bool) (d : ℕ)
    (f : ∀ n, BitRecord.Format m (u n)) where
  size : Counter input d (fun n _ _ => u n)
  cell : ∀ {i : ∀ n, X n → List ℕ → ℕ}, Counter input d i →
    Read input d (fun n x r => getFormat (f n) (i n x r))

namespace Layout

def fixed (a : BitRecord.Format m b) : Layout input d (fun _ => a) where
  size := Counter.const b
  cell i := ((Read.truncate b i).map (fun j => getFormat a j.val)).congr (by
    intro n x r _
    exact fixed_at a _)

def zeros (size : Counter input d (fun n _ _ => u n)) :
    Layout (m:=m) input d (fun n => BitRecord.lit (BitRecord.zero (u n))) where
  size := size
  cell _ := (Read.const (.inl false : Bool ⊕ Fin m)).congr (by
    intros
    simp [getFormat,BitRecord.lit,BitRecord.zero])

def join (a : Layout input d f) (b : Layout input d g) :
    Layout input d (fun n => BitRecord.cat (f n) (g n)) where
  size := a.size.add b.size
  cell i := ((Read.lt i a.size).chooseRead (a.cell i) (b.cell (i.sub a.size))).congr (by
    intros
    simp only [join_at,decide_eq_true_eq])

end Layout
end Match

def formatReader (p : Profile) (m₀ : Field p) {w : ℕ → ℕ} {X : ℕ → Type}
    {input : ∀ n, X n → List Bool} {d : ℕ} {i : ∀ n, X n → List ℕ → ℕ}
    (W : Counter input d (fun n _ _ => w n)) (k : Counter input d i) :
    Read input d (fun n x r => getFormat (BitRecord.selectionFormat m₀ (w n)) (i n x r)) :=
  let a := 1+addressWidth p
  let head := Match.Layout.fixed (input:=input) (d:=d) (m:=a)
    (BitRecord.lit (fun _ : Fin 1 => true))
  let size := (Counter.const (Source.frameWidth p)).add (W.add (Counter.const 1))
  let pad := Match.Layout.zeros (m:=a) size
  let payload := Match.Layout.fixed (input:=input) (d:=d) (BitRecord.input a)
  let tail := Match.Layout.fixed (input:=input) (d:=d) (m:=a) (BitRecord.lit (bytes _ m₀))
  (head.join ((head.join (pad.join payload)).join tail)).cell k


end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
