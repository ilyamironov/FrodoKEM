import BitContract
import ReaderPrices
import Storage

/-! Exact obstructions for the exhaustive implementation, even with direct
CNOT captures. The lower bound follows from the calls of the actual parsed
machine, independently of how the printer is implemented. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.BitContract
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit
open Frodo.KEM (Profile)
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Figure5ExpansionAtom (byte_card)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

def privateRows (pk field salt body : ℕ) :=
  2^pk + (2^(field + (field + salt)) + 2^(body + (salt + field)))

def privateCount (p : Profile) := privateRows (128 + 8*p.n*p.d) (8*p.secBytes)
  (8*p.saltBytes) ((8*p.n+64)*p.d)

theorem private_count (p : Profile) :
    Fintype.card (Figure5QuantumCPA.Addr p) = privateCount p := by
  have hf : Fintype.card (Field p) = 2^(8*p.secBytes) := byte_card _
  have hs : Fintype.card (Salt p) = 2^(8*p.saltBytes) := byte_card _
  simp only [Figure5QuantumCPA.Addr,Derive,Final,Fintype.card_sum,Fintype.card_prod,
    Storage.pub_card,Storage.body_card,hf,hs,← pow_add,privateCount,privateRows]

theorem shared_count (p : Profile) :
    Fintype.card (Shared.Address p) = 2^(8*p.seedSEBytes + 1) := by
  have hs : Fintype.card (Seed p) = 2^(8*p.seedSEBytes) := byte_card _
  simp only [Shared.Address,Fintype.card_sum,hs,pow_succ,Nat.mul_two]

theorem literal_bits (p : Profile) :
    MatrixOracle.slots p =
      2^(8*p.seedSEBytes+1) * (512*p.n+1025) + privateCount p * (p.secBytes*8) := by
  unfold MatrixOracle.slots Fetch.Location
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,shared_count,private_count,row_length]

theorem literal_640 (gen : Frodo.KEM.Generator) :
    MatrixOracle.slots ⟨.l640,.standard,gen⟩ =
      2^257*328705 + (2^76928 + (2^512 + 2^78144))*128 := by
  rw [literal_bits,privateCount,privateRows]
  simp only [Profile.n,Profile.d,Profile.seedSEBytes,Profile.saltBytes,Profile.secBytes,Profile.b]


open Routed.Joint.Switch.Focus
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [LinearOrder (Derive p)] [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-- Even a printer with free random access to the stored local gates must
emit enough tokens to account for every private call. -/
theorem printer_lower (n : ℕ) (A : MatrixOracle.Oracle p)
    (v : PublicData p (U n) (C n)) (tape : Tape p) :
    2*privateCount p ≤ 10*(monitor a sz).uniform.time n + 7 := by
  have eq : ((monitor a sz).code (probes a n) n A v).program.calls =
      2 * Fintype.card (Figure5QuantumCPA.Addr p) := (batched_ports a sz n A v tape).2.2
  have h := (monitor a sz).calls (probes a n) n A v
  rw [eq,private_count] at h
  exact h

theorem excludes (cs : List ℕ) (n : ℕ) (A : MatrixOracle.Oracle p)
    (v : PublicData p (U n) (C n)) (tape : Tape p)
    (small : 10*BitBudget.eval cs (size (caps:=C) a n)+7 < 2*privateCount p) :
    ¬ Paid sz a (monitor a sz) cs n := by
  intro paid
  have g : (monitor a sz).uniform.time n ≤ BitBudget.eval cs (size (caps:=C) a n) := paid.clock
  exact (Nat.not_lt_of_ge ((printer_lower a sz n A v tape).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 10 g) 7))) small

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.BitContract
