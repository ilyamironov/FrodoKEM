import BitShortRowsPrint
import BitAffine
import UniformRuntime

/-! Unary generators use a common affine machine. Width includes all
digest slices and a fixed surplus. The parser adds one scratch wire.
The printer clock, number of bits written and decoded instruction count
are three different sizes. -/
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

abbrev Unary (f : ℕ → ℕ) :=
  Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (f n) true)

def meter (plus : Bool) (k c : ℕ) {f : ℕ → ℕ} (eq : ∀ n, f n = users plus n*k+c) :
    Unary f where
  machine := Affine.machine k (plus.toNat*k+c)
  time := Affine.time k (plus.toNat*k+c)
  polynomial := (Affine.uniform k (plus.toNat*k+c)).polynomial
  generates n _ := by
    rw [eq,users,Nat.add_mul,Nat.mul_comm n k,Nat.add_assoc]
    exact Affine.emits _ _ _

theorem meter_costs (plus : Bool) (k c : ℕ) {f : ℕ → ℕ}
    (eq : ∀ n, f n = users plus n*k+c) (n : ℕ) :
    let g := meter plus k c eq
    let b := plus.toNat*k+c
    g.machine.states = k+b+2 ∧
    g.time n = (k+1)*n+b+2 ∧
    g.space n 0 = k+b+12+3*n+8*((k+1)*n+b+2) :=
  Affine.costs k (plus.toNat*k+c) n

variable (p : Profile) (plus : Bool)

def widthGen (w : ℕ) : Unary (fun n => Rows.slots p (users plus n)+w) :=
  meter plus (field p) w (fun _ => rfl)

def boundGen : Unary (steps p plus) :=
  meter plus (keyWidth p+2) (2*field p+19) (by
    intro n
    rw [steps,Nat.mul_comm (keyWidth p+2),Nat.add_assoc])

def bitsGen : Unary (fun n => dataSize p (users plus n)) :=
  meter plus (keyWidth p) (2*(field p+8)) (fun _ => rfl)

/-- Use offset 0 for the list, 1 for the boot block, and 7 for
the entire compiled script. The script has no probe cells. -/
def instructionGen (extra : ℕ) : Unary (fun n => users plus n*(field p+8)+extra) :=
  meter plus (field p+8) extra (fun _ => rfl)

theorem generated (w n : ℕ) :
    unaryValue (widthGen p plus w) n = Rows.slots p (users plus n)+w ∧
    unaryValue (boundGen p plus) n = steps p plus n ∧
    unaryValue (bitsGen p plus) n = dataSize p (users plus n) ∧
    unaryValue (instructionGen p plus 0) n = users plus n*(field p+8) ∧
    unaryValue (instructionGen p plus 1) n = users plus n*(field p+8)+1 ∧
    unaryValue (instructionGen p plus 7) n = users plus n*(field p+8)+7 :=
  ⟨unaryValue_eq _ _,unaryValue_eq _ _,unaryValue_eq _ _,unaryValue_eq _ _,
    unaryValue_eq _ _,unaryValue_eq _ _⟩

theorem clock_cost (n : ℕ) :
    let g := boundGen p plus
    let k := keyWidth p + 2
    let b := plus.toNat*k + (2*field p+19)
    g.machine.states = k+b+2 ∧
    g.time n = (k+1)*n+b+2 ∧
    g.space n 0 = k+b+12+3*n+8*((k+1)*n+b+2) := by
  unfold boundGen
  exact meter_costs _ _ _ _ _

variable {p : Profile} (n : ℕ) {c : ℕ} (cache : Bool) (z : Packet p (users plus n) c)

/-- Execute the printer using its generated unary fuel. -/
def output := ((machine p plus).run n (serial cache z) (unaryValue (boundGen p plus) n)).output

theorem printed : output plus n cache z = stream z.1.keys := by
  rw [output,unaryValue_eq]
  exact (serial_emit plus n cache z).2

theorem measured (w : ℕ) :
    let u := users plus n
    let bs := output plus n cache z
    bs.length = unaryValue (bitsGen p plus) n ∧
    decode p u w bs = (some (Rows.code z.1.keys w),unaryValue (bitsGen p plus) n) ∧
    expanded p u w bs = some (Rows.tape z.1.keys w) ∧
    script p u w bs = some (parse (Rows.slots p u+w) (Rows.tape z.1.keys w)) := by
  rw [printed,unaryValue_eq]
  exact ⟨stream_length _,roundtrip _ _,expanded_eq _ _,script_eq _ _⟩

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand.Binary.Short.Batch
