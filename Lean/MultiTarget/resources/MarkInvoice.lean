import MarkBudget

/-! The bounds here price a full uniform print and one execution of
the elementary marker. Separate space is reserved for the printed
program even while the machine still has its own output tape. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf any_eval any_size both either eqBit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable (p : Profile) {users caps : ℕ → ℕ} (sz : Sizes users caps)
local notation "m₀" => Uniform.packetPrinter p (test p) sz
local notation "timer" => Uniform.packetClock p (test p) sz
local notation "mem" => Uniform.packetSpace p (test p) sz

def time (j : ℕ) := timer j + (gates p (users j)+1)
def space (j : ℕ) := mem j + bitLength p (users j) + qubits p (users j)

theorem polynomial :
    Poly (time p sz) ∧ Poly (space p sz) ∧ Poly (m₀).time ∧
    Poly (fun j => gates p (users j)) ∧ Poly (fun j => qubits p (users j)) ∧
    Poly (fun j => bitLength p (users j)) := by
  obtain ⟨pr,t,_,w⟩ := Uniform.packet_polynomial p (test p) sz
  obtain ⟨_,g,q,b⟩ := poly p sz.polynomial.1
  exact ⟨t.add (g.add (Poly.const 1)),(w.add b).add q,pr,g,q,b⟩

variable (j : ℕ) (z : Packet p (users j) (caps j))
local notation "U" => users j
local notation "g₀" => emit p U

theorem printed :
    let m := m₀
    let run := m.machine.run j (serial true z)
    let raw := (run (m.time j)).output
    (run (m.time j)).state = none ∧ raw = AddressWire.Binary.encode g₀ ∧
    AddressWire.Binary.parse p (dataBits p U+scratchBits p U) raw = some g₀ ∧
    raw.length ≤ bitLength p U := by
  obtain ⟨_,done,parse,len,_⟩ := Uniform.packet_emitted p (test p) sz j z
  exact ⟨done,Uniform.packet_output p (test p) sz j z,parse,
    (le_min_iff.mp len).2.trans (length_bound p U)⟩

theorem invoice (fee : ℕ) :
    let m := m₀
    let run := m.machine.run j (serial true z)
    let raw := (run (m.time j)).output
    m.machine.states + m.time j + AddressWire.bill fee g₀ ≤ time p sz j ∧
    ∀ s ≤ m.time j, (run s).space + raw.length +
      Storage.bits (AddressWire.Space p (width p U)) ≤ space p sz j := by
  obtain ⟨tm,_,_,len,room⟩ := Uniform.packet_emitted p (test p) sz j z
  obtain ⟨_,price,_,work⟩ := physical p U fee
  have cap := (le_min_iff.mp len).2.trans (length_bound p U)
  exact ⟨Nat.add_le_add tm (Nat.add_le_add_right price 1),
    fun s hs => Nat.add_le_add (Nat.add_le_add (room s hs) cap) work⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
