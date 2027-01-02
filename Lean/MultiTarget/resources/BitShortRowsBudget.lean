import BitShortRowsConcrete

/-! Charge the multiplication tensor once in time and once in space.
An execution with j amplification iterations uses 2*j+1 passes. A
single seed for the whole window is obtained by choosing j equal
to the maximum iteration count. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit Assembly Fetch RewindAmplify PrivateCoins
open BitRecord.Reply.Digest
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Figure5LimitedEncoding (bits)
open SHAKEMatrix Figure5MixtureSecurity Figure5QuantumCPA GHS25.Selector GHSFrodo

def budget (u j : ℕ) := (2*j+1)*(2*u)

def tensor (p : Profile) := (bits p)^3+1

def totalTime (p : Profile) (plus : Bool) (w n j : ℕ) :=
  chargedTime p plus w n (budget (users plus n) j) j + tensor p

def totalSpace (p : Profile) (plus : Bool) (w n a t j : ℕ) :=
  chargedSpace p plus w n a t (budget (users plus n) j) + tensor p

variable {p : Profile} (plus : Bool) (w n : ℕ) {c : ℕ} (cache : Bool)
  (z : Packet p (users plus n) c) (t j : ℕ)

theorem tensor_charge :
    let u := users plus n
    let bs := output plus n cache z
    let v := Rows.slots p u+w
    let d := budget u j
    match expanded p u w bs with
    | none => False
    | some xs =>
      (2*j+1)*((parse v xs).compile t).program.calls = d ∧
      printTime p plus w n + (decode p u w bs).2 + seedBits d (bits p) +
        physical v t d j xs + ((bits p)^3+1) = totalTime p plus w n j ∧
      totalSpace p plus w n (serial cache z).length t j ≤
        printSpace p plus w n (packetBits p cache u c) + seedBits d (bits p) +
          unitCost p t v d + ((bits p)^3+1) := by
  have h := measured_cost p plus w n cache z (budget (users plus n) j) j t
  rw [printed] at h ⊢
  dsimp only at h ⊢
  rw [expanded_eq] at h ⊢
  refine ⟨congrArg ((2*j+1)*·) (compiled z.1.keys w t).2,?_,?_⟩
  · exact congrArg (· + tensor p) h.1
  · exact Nat.add_le_add_right h.2 _

theorem preservation_tensor (p : Profile) (plus cache : Bool) (w : ℕ)
    {caps ts js : ℕ → ℕ} (hc : Poly caps) (ht : Poly ts) (hj : Poly js) :
    Poly (fun i => totalTime p plus w i (js i)) ∧
    Poly (fun i => totalSpace p plus w i
      (packetBits p cache (users plus i) (caps i)) (ts i) (js i)) := by
  have hu : Poly (users plus) := Poly.size.add (Poly.const _)
  have hd : Poly (fun i => budget (users plus i) (js i)) :=
    (((Poly.const 2).mul hj).add (Poly.const 1)).mul ((Poly.const 2).mul hu)
  obtain ⟨a,b⟩ := preservation p plus w cache hc ht hd hj
  exact ⟨a.add (Poly.const (tensor p)),b.add (Poly.const (tensor p))⟩

/-- The actual decoded script uses the budget for the maximum draw.
Its mean success over the finite seed agrees with the mean success
over a random private table, including on amplified executions. -/
theorem coins_exact (mode : Public.Mode) (T : Table p) :
    let u := users plus n
    let d := budget u (Meter.draws mode - 1)
    match script p u w (output plus n cache z) with
    | none => False
    | some s =>
      mean (flat (Coins p d)) (fun seed =>
        Hybrid.win (((s.compile t).atTape (eval seed)).output T mode)) =
      mean (flat (PrivateCoins.Tape p)) (fun h =>
        Hybrid.win (((s.compile t).atTape h).output T mode)) := by
  have pos : 0 < Meter.draws mode := by
    cases mode with
    | once => exact Nat.zero_lt_one
    | amplified l h => exact h
  have eq : budget (users plus n) (Meter.draws mode - 1) =
      Program.total mode (2*users plus n) := by
    rw [budget,Program.total]
    congr 1
    omega
  dsimp only
  rw [printed,eq,script_eq]
  let b := (parse (Rows.slots p (users plus n)+w) (Rows.tape z.1.keys w)).compile t
  exact b.program.same b.initial b.hits T _ (compiled z.1.keys w t).2.le mode

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
