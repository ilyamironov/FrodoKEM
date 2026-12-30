import MonitorWork

/-! Polynomial bounds for the emitted monitor, including finite coins,
amplification and scratch space. Only external rates and source sizes
are hypotheses. The compiler supplies the pass counts. -/
namespace Frodo.Security.SeedOnly.Assembly
open Frodo.KEM (Profile)
open QuantumPuncture.Rewind Simulation PrivateCoins
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 5500

/-- Exactly the fields inherited by the compiler from its caller. -/
structure PublicCosts (b : ℕ → Budget) : Prop where
  users : Poly fun n => (b n).users
  cap : Poly fun n => (b n).cap
  address : Poly fun n => (b n).address
  seed : Poly fun n => (b n).seed
  field : Poly fun n => (b n).field
  unit : Poly fun n => (b n).unit
  access : Poly fun n => (b n).access
  frontTime : Poly fun n => (b n).frontTime
  frontSpace : Poly fun n => (b n).frontSpace

variable {b : ℕ → Budget} {t r width : ℕ → ℕ}

theorem budget_regular (pub : PublicCosts b) (ht : Poly t) (hr : Poly r) (hw : Poly width) :
    Regular (fun n => budget (b n) (t n) (r n) (width n)) := by
  have count := (((Poly.const 8).mul ht).add (Poly.const 3)).mul hr
  have two := (Poly.const 2).mul ht
  have flag : Poly (fun n => Nat.clog 2 (2*t n + 2)) :=
    (two.add (Poly.const 2)).of_le fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact ⟨pub.users,pub.cap,ht,count,count,count.add (two.add (Poly.const 4)),flag.add hw,
    pub.address,pub.seed,pub.field,pub.unit,pub.access,pub.frontTime,pub.frontSpace⟩

/-- Each family can vary the profile, register type, public input, draw
and private coefficients. No pass count is supplied for the compiled code. -/
theorem script_preservation {profiles : ℕ → Profile} {K : ℕ → Type}
    [∀ n, Fintype (K n)] (s : ∀ n, Script (profiles n) (K n))
    (pub : PublicCosts b) (ht : Poly t) (hr : Poly r) (hw : Poly width)
    (len : ∀ n, (s n).cells.length = t n) (prims : ∀ n, (s n).Small (r n))
    (bits : ∀ n, Storage.bits (K n) ≤ width n)
    (field : ∀ n, (b n).field = Figure5LimitedEncoding.bits (profiles n))
    (mode : ℕ → Public.Mode) (window : Poly fun n => Meter.draws (mode n))
    (j : ∀ n, Fin (Meter.draws (mode n)))
    (seed : ∀ n, Coins (profiles n)
      ((budget (b n) (t n) (r n) (width n)).length (Meter.draws (mode n)))) :
    Poly (fun n => Wire.monitorTime (budget (b n) (t n) (r n) (width n))
      ((s n).compile (t n)) (Meter.draws (mode n)) (j n) (seed n)) ∧
    Poly (fun n => Wire.monitorSpace (budget (b n) (t n) (r n) (width n))
      ((s n).compile (t n)) (Meter.draws (mode n))) :=
  Wire.monitor_preservation (budget_regular pub ht hr hw) (fun n => (s n).compile (t n))
    (fun n => (s n).bounded (b n) (r n) (width n) (len n) (prims n) (bits n))
    field mode window j seed

end
end Frodo.Security.SeedOnly.Assembly
