import DispatchAdaptive
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}
open Control.Structural (Pass Inst tick)


def index : Pass → ℕ
  | .pre i | .post i => i
  | _ => 0

theorem index_advance (A : Pass) : index (Control.Structural.advance A) ≤ index A := by
  cases A with
  | pre i | post i => cases i <;> simp [index,Control.Structural.advance]
  | _ => exact le_rfl

def fits (A : Pass) (i : ℕ) : Effect p w u → Prop
  | .inr (B,j,k) => j+k ≤ i ∧ index B ≤ index A
  | .inl none => True
  | .inl (some v) => ∀ d, v.position d ≤ d+i

private theorem fits_ordinary (A : Pass) (i : ℕ) (v : Code p w u)
    (h : ∀ d, v.position d ≤ d+i) : fits A i (ordinary A v) := by
  unfold ordinary
  split <;> simp [fits,h]

private theorem fits_probe (A : Pass) (i : ℕ) (v r : Code p w u)
    (h : ∀ d, v.position d ≤ d+i) (f : ∀ d, r.position d ≤ d+i) :
    fits A i (probe A v r) := by
  unfold probe
  split <;> simp [fits,h,f]

theorem fits_request (A : Pass) (j : Fin u) (ct : Cipher p) (t : PairTag p) (i : ℕ) :
    fits A i (request (w:=w) A j ct t i) := by
  match i with
  | 0 =>
    rw [request]
    split
    · apply fits_ordinary; simp [Code.position]
    · trivial
  | 1 =>
    rw [request]
    split
    · apply fits_probe <;> simp [Code.position]
    · trivial
  | 2 =>
    rw [request]
    split
    · unfold ordinary
      split <;> simp [fits,Code.position]
    · trivial
  | 3 =>
    rw [request]
    split
    · unfold ordinary
      split <;> simp [fits,Code.position]
    · trivial
  | i+4 => exact ⟨by omega,index_advance A⟩

theorem fits_route (A : Pass) (i : ℕ) (t : PairTag p) (b : Bool) (cmd : Command p w u) :
    fits A i (route A i t b cmd) := by
  cases cmd with
  | idle | challenge => exact ⟨le_rfl,le_rfl⟩
  | gate | expand =>
    cases i
    · apply fits_ordinary; simp [Code.position]
    · exact ⟨by omega,le_rfl⟩
  | transform =>
    match i with
    | 0 => apply fits_ordinary; simp [Code.position]
    | 1 => apply fits_ordinary; simp [Code.position]
    | 2 => apply fits_probe <;> simp [Code.position]
    | i+3 => exact ⟨by omega,index_advance A⟩
  | observe =>
    cases i
    · rw [route]; split
      · apply fits_ordinary; simp [Code.position]
      · trivial
    · exact ⟨le_rfl,le_rfl⟩
  | submit =>
    rw [route]
    split
    · exact ⟨le_rfl,le_rfl⟩
    · exact fits_request A _ _ _ _

theorem pulse_bound {A B : Pass} {i j k : ℕ} {op : Opcode p} {z : Key p w u c}
    (h : pulse A i op z = .inr (B,j,k)) : j+k ≤ i ∧ index B ≤ index A := by
  have f : fits A i (pulse A i op z) := fits_route _ _ _ _ _
  rw [h] at f
  exact f

theorem pulse_pos {A : Pass} {i : ℕ} {op : Opcode p} {z : Key p w u c} {v : Code p w u}
    (h : pulse A i op z = .inl (some v)) (d : ℕ) : v.position d ≤ d+i := by
  have f : fits A i (pulse A i op z) := fits_route _ _ _ _ _
  rw [h] at f
  exact f d

variable [NeZero u] (V : View p u c)

theorem replay_position (ops : List (Opcode p)) (s : Status p w u c) (A : Pass)
    (i d : ℕ) (k : Code p w u) (r : ℕ) (h : replay V ops s A i d = some (k,r)) :
    r ≤ d+i := by
  induction ops generalizing s A i d with
  | nil => cases h
  | cons op ops ih =>
    rcases s with ⟨a,b⟩|e
    · rw [replay] at h
      rcases eq : pulse A i op (key V op a b) with (_|v)|⟨B,j,t⟩
      · simp [eq,emit] at h
      · simp [eq,emit] at h
        exact h.2 ▸ pulse_pos eq d
      · rw [eq] at h
        have step := ih _ B j (d+t) h
        have le := (pulse_bound eq).1
        omega
    · cases h

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse
