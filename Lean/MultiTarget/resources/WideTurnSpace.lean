import WidePortSparseCost

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed
open QuantumLimitedBitCost

/-! The final detector may require its own suffix of any polynomial
width. The extra bit on that suffix is its answer wire. The route
workspace, finite tape and Horner scratch are charged independently. -/

variable {seed field salt row addr work clock slack slots key depth detector : ℕ → ℕ}

theorem reserve_poly (hn : Poly slots) (hs : Poly seed) (he : Poly key)
    (ha : Poly addr) (hk : Poly slack) :
    Poly (fun i => reserveBits (slots i) (seed i) (key i) (addr i) (slack i)) := by
  have one := Poly.const 1
  have three := Poly.const 3
  have tmp := ha.add (he.add (hs.add (hs.add three)))
  have ctrl := hs.add tmp
  have bank := (one.add hs).add ((one.add hs).add (hn.mul (one.add (he.add (one.add hs)))))
  have route := (three.mul (Simulation.routing hn he hs)).add (Poly.const 2)
  exact tmp.add ((one.add (ctrl.add three)).add ((bank.add route).add hk))

theorem aux_poly (hs : Poly seed) (hf : Poly field) (hz : Poly salt)
    (hr : Poly row) (ha : Poly addr) (hw : Poly work) (hq : Poly clock) (hk : Poly slack) :
    Poly (fun i => reserveBits (cap (clock i)+2) (seed i) (field i+(field i+salt i))
      (addr i) (spareBits (seed i) (field i) (salt i) (row i) (addr i) (work i) (slack i))) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have three := Poly.const 3
  have port := ((one.add (hs.add hs)).add hr).add (ha.add hf)
  have index := hf.add (hf.add hz)
  have entry := (((three.add (port.add hs)).add (hw.add one)).add index).add hf
  exact reserve_poly ((two.mul (hq.add hq)).add two) hs index ha ((entry.add three).add hk)

theorem wires_poly (hs : Poly seed) (hf : Poly field) (hz : Poly salt)
    (hr : Poly row) (ha : Poly addr) (hw : Poly work) (hq : Poly clock) (hk : Poly slack) :
    Poly (fun i => wires (seed i) (field i) (salt i) (row i) (addr i) (work i) (clock i) (slack i)) :=
  allocation_poly hs hf hz hr ha hw hq (aux_poly hs hf hz hr ha hw hq hk)

def spaceBound (seed field salt row addr work clock slack depth detector : ℕ) :=
  let hw := portBits seed field row addr
  let memory := wires seed field salt row addr work clock slack
  (detector+1) + (hw + (memory+(hw+3)) + (hw+1) + seedBits depth addr + queryWork depth addr)

theorem space_poly (hs : Poly seed) (hf : Poly field) (hz : Poly salt)
    (hr : Poly row) (ha : Poly addr) (hw : Poly work) (hq : Poly clock) (hk : Poly slack)
    (hd : Poly depth) (hl : Poly detector) :
    Poly (fun i => spaceBound (seed i) (field i) (salt i) (row i) (addr i)
      (work i) (clock i) (slack i) (depth i) (detector i)) := by
  have one := Poly.const 1
  have port := ((one.add (hs.add hs)).add hr).add (ha.add hf)
  have memory := wires_poly hs hf hz hr ha hw hq hk
  obtain ⟨hash,bank⟩ := finite_coins hd ha
  have body := port.add (memory.add (port.add (Poly.const 3)))
  exact (hl.add one).add (((body.add (port.add one)).add bank).add hash)

theorem extended_footprint (p : Profile) (w q k b l : ℕ) :
    let n := BitSparse.width p w q (reserveSize p w q k)+1
    (l+1) + (portWidth p + (Wide.span p n+1) + (portWidth p+1) +
      seedBits b (bits p) + Horner.scratch p (2*b)) ≤
    spaceBound (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes) (rowBits p)
      (bits p) w q k b l := Nat.add_le_add_left (footprint p w q k b) _

theorem reserveSize_poly {P : ℕ → Profile}
    (hs : Poly (fun i => 8*(P i).seedSEBytes)) (hf : Poly (fun i => 8*(P i).secBytes))
    (hz : Poly (fun i => 8*(P i).saltBytes)) (hr : Poly (fun i => rowBits (P i)))
    (ha : Poly (fun i => bits (P i))) (hw : Poly work) (hq : Poly clock) (hk : Poly slack) :
    Poly (fun i => reserveSize (P i) (work i) (clock i) (slack i)) := by
  simp only [reserveSize,exact_scratch,spare_bits]
  exact aux_poly hs hf hz hr ha hw hq hk

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse
