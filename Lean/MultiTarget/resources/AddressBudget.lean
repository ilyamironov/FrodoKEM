import AddressCost
import AddressFrameCost
import AddressParseCostBound
import PublicPlaced
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

open Simulation UniformCircuit MatrixOracle
open Binary (Listing Printers emit)
namespace Budget
variable {U C W : ℕ → ℕ} {l : ∀ i, Packet p (U i) (C i) → Listing p (W i)}
    (m : Printers (MatrixOracle.Packed.PacketBits p U C) l)
    (wg : Uniform (fun _ (_ : Unit) => []) (fun n _ => List.replicate (W n) true))
    (T R : ℕ → ℕ)

def input (p : Profile) (u c : ℕ) := inputSize p u c + u*(p.n*(p.n*p.d))
def prep (p : Profile) (u c : ℕ) :=
  input p u c + u*c + drawBits p u c + ((bits p)^3+1) + u*p.n*rowPrice p
def bank (p : Profile) (u c : ℕ) :=
  input p u c + drawBits p u c + ((bits p)^3+1) + addressBits p

/-- The padded clock is generated on the empty input. It fixes the
seed length before any public data are received. -/
def g (i : ℕ) := m.uniform.withClock.1.time i
def overhead (i : ℕ) :=
  wg.time i + m.uniform.withClock.2.time i + prep p (U i) (C i)
def buffers (i : ℕ) :=
  wg.space i 0 + m.uniform.withClock.2.space i 0 + bank p (U i) (C i)
def time (i : ℕ) :=
  overhead m wg i + g m i + Binary.Paid.time p (W i) (g m i) +
    cost p (W i) (T i) (g m i) (R i)
def space (i : ℕ) :=
  buffers m wg i + m.uniform.withClock.1.space i (input p (U i) (C i)) +
    Binary.Paid.space p (W i) (g m i) + memory p (W i) (T i) (g m i) (R i)

variable (i : ℕ) (z : Packet p (U i) (C i))
def output := (m.uniform.withClock.1.machine.run i (serial true z) (g m i)).output
local notation "raw" => output m i z
local notation "d" => depth (g m i) (R i)
local notation "t" => T i
local notation "ws" => W i
local notation "ls" => l i z

theorem packet :
    (decoded (p:=p) (w:=ws) run raw) = interpret run ls ∧
    raw = (m.uniform.machine.run i (serial true z) (m.uniform.time i)).output := by
  have h : raw = emit ls := (m.uniform.withClock.1.generates i z).2
  rw [h,decoded_emit]
  exact ⟨rfl,(m.uniform.generates i z).2.symm⟩

theorem paid (k j : ℕ) (hk : k ≤ g m i) (hj : j ≤ R i) :
    ∃ b, Binary.Paid.read p ws (g m i) raw = some (ls,b) ∧
      (2*j+1)*((decoded (p:=p) (w:=ws) run raw).compile t).program.calls ≤ d ∧
      overhead m wg i + g m i + b.time + (seedBits d (bits p) + fee d j ls)
        ≤ time m wg T R i ∧
      buffers m wg i + (m.uniform.withClock.1.machine.run i (serial true z) k).space + b.space +
        ((Storage.bits (Space p (ws+1)) + (portWidth p+1) + Horner.scratch p (2*d) +
          seedBits d (bits p)) + (2*t+2 + (portWidth p + width p (ws+1)))) ≤ space m wg T R i := by
  have h : raw = emit ls := (m.uniform.withClock.1.generates i z).2
  have len : (emit ls).length ≤ g m i := m.uniform.withClock.1.length i z
  have hl : (MatrixOracle.Packed.PacketBits p U C i z).length ≤ input p (U i) (C i) :=
    (serial_exact true z).le
  rw [h]
  obtain ⟨b,e,ht,hb⟩ := Binary.Paid.run ls (g m i) len
  obtain ⟨hc,hx,hs⟩ := limit ls t (g m i) (R i) j hj len
  exact ⟨b,e,hc,Nat.add_le_add (Nat.add_le_add_left ht _) hx,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
      (m.uniform.withClock.1.space_bound i z hl hk) _) hb) hs⟩

theorem polynomial (sz : Sizes U C) (ht : Poly T) (hr : Poly R) :
    Poly (time m wg T R) ∧ Poly (space m wg T R) := by
  obtain ⟨hu,hc⟩ := sz.polynomial
  have hw : Poly W := by simpa using wg.output_poly (fun _ => ())
  have hp : Poly (fun _ => portWidth p) := Poly.const _
  have hg : Poly (g m) := m.uniform.withClock.1.polynomial
  have hi : Poly (fun i => input p (U i) (C i)) :=
    (inputSize_poly p hu hc).add (hu.mul (Poly.const _))
  have hd := drawBits_poly p hu hc
  have pre : Poly (fun i => prep p (U i) (C i)) :=
    (((hi.add (hu.mul hc)).add hd).add (Poly.const _)).add ((hu.mul (Poly.const _)).mul (Poly.const _))
  have data : Poly (fun i => bank p (U i) (C i)) :=
    ((hi.add hd).add (Poly.const _)).add (Poly.const _)
  obtain ⟨pt,ps⟩ := polynomial_cost (P:=fun _ => p) hp hw ht hg hr
  have dt := Binary.Paid.time_poly (P:=fun _ => p) hp hw hg
  have ds := Binary.Paid.space_poly (P:=fun _ => p) hp hw hg
  have aux := (wg.polynomial.add m.uniform.withClock.2.polynomial).add pre
  have mem := ((wg.space_poly (Poly.const 0)).add (m.uniform.withClock.2.space_poly (Poly.const 0))).add data
  exact ⟨((aux.add hg).add dt).add pt,((mem.add (m.uniform.withClock.1.space_poly hi)).add ds).add ps⟩

end Budget
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
