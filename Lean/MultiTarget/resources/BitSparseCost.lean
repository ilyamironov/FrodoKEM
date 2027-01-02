import BitSparseLayout
import RouteEmbedAction
import StructPrice

/-! # Prices as polynomials of the represented bit lengths

The arithmetic estimates allow *all* the lengths to vary. The connection
to the physical reader is pointwise at each profile. The tape estimate
takes the maximum local block length as input. The command estimate
below discharges that input for the direct actions. Description generation
and public input loading are separate schedule costs.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation PrivateCoins Assembly UniformCircuit Physical
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

def portBits (seed field row addr : ℕ) := 1+(seed+seed)+row+(addr+field)

def actionCost (seed field salt row addr work : ℕ) :=
  let a := portBits seed field row addr
  let e := 3+(a+seed)+(work+1)+(field+field+salt)+field
  17*seed+15 + (17*seed+15)*localRate a + (34*e+33)

theorem port_bits (p : Profile) :
    portWidth p = portBits (8*p.seedSEBytes) (8*p.secBytes) (rowBits p) (bits p) := by
  unfold portWidth keyBits portBits
  rw [Nat.mul_comm p.secBytes]

theorem action_cost (p : Profile) (w : ℕ) :
    RoutedGate.bound p w = actionCost (8*p.seedSEBytes) (8*p.secBytes) (8*p.saltBytes)
      (rowBits p) (bits p) w := by
  unfold RoutedGate.bound Source.Translate.spill actionCost
  rw [port_bits]
  unfold entryWidth Source.frameWidth keyBits QuantumSparseStorage.SlotGates.addressWidth
    Figure5QuantumCPA.width portBits
  ring

/-- At the standard 640 parameters each sparse slot is 770 bits.
The second count includes both ports, history, scratch and the answer.
The last count is the conservative direct-command bound, not a count
for a particular command. These formulas hold for both generators. -/
theorem standard640 (gen : Frodo.KEM.Generator) (w q k : ℕ) :
    let p : Profile := ⟨.l640,.standard,gen⟩
    tableWidth p (QuantumSparseStorage.SlotGates.addressWidth p) (2*(q+q)) = (4*q+2)*770 ∧
    portWidth p + (width p w q k + 1) = 409546+w+q*(820118+2*w)+k ∧
    RoutedGate.bound p w = 44515715839+34*w := by
  intro p
  have n : p.n = 640 := rfl
  have seed : p.seedSEBytes = 32 := rfl
  have sec : p.secBytes = 16 := rfl
  have salt : p.saltBytes = 32 := rfl
  have m : bits p = 78273 := by
    unfold bits Figure5LimitedEncoding.extra Profile.pkBytes Profile.packedBytes
    rw [n,sec,salt,show p.d = 15 by rfl]
    decide
  have hr : rowBits p = 328705 := by
    unfold rowBits
    rw [(AdaptiveNoise.slot_counts p.n).1,(AdaptiveNoise.slot_counts p.n).2,n]
  rw [table_bits,allocated_bits,action_cost,hr,seed,sec,salt,m]
  refine ⟨rfl,?_,?_⟩
  · unfold bitCount
    ring
  · unfold actionCost portBits localRate
    ring

/-- Fixed-record parsing, randomness, the one-hot flag bank and all
queries to the reversible finite-coins evaluator are charged here.
`port` counts the header and `work` excludes the last answer bit. -/
def charge (port addr work depth probes limit log : ℕ) : ℕ × ℕ :=
  let tokens := Routed.tokens work depth probes limit
  let calls := Routed.calls work depth probes limit log
  let start := tokens*(4*(23+2*port+3*(work+1)+5+(tokens+1))) + log + seedBits calls addr
  let localCost := localRate port + flagRate probes (port+work+1)
  let perOp := localCost + queryWork calls addr
  (start + localCost + (calls+2*2^log)*perOp, start + perOp)

theorem charge_eq (p : Profile) (w d q r l : ℕ) :
    charge (portWidth p) (bits p) w d q r l =
      (Routed.elapsed p w d q r l,Routed.space p w d q r l) := rfl

theorem run_bound {p : Profile} {w d q k r l : ℕ}
    (a : Routed.Pieces p (width p w q k)) (h : Routed.Sized a d (q+q) r)
    (j : Fin (2^l)) (seed : Coins p (Routed.calls (width p w q k) d (q+q) r l)) :
    let W := width p w q k
    let price := charge (portBits (8*p.seedSEBytes) (8*p.secBytes) (rowBits p) (bits p))
      (bits p) W d (q+q) r l
    Routed.bootCost p W d (q+q) r l + rate p (q+q) W +
      physical W (q+q) (Routed.calls W d (q+q) r l) j.val (Routed.emit a d (q+q)) ≤ price.1 ∧
    Routed.memory p W d (q+q) r l ≤ price.2 := by
  intro W price
  unfold price
  rw [← port_bits,charge_eq]
  exact Routed.run_bound a h j seed

variable {seed field salt row addr work clock scratch : ℕ → ℕ}

theorem allocation_poly (hs : Poly seed) (hf : Poly field) (hz : Poly salt)
    (hr : Poly row) (ha : Poly addr) (hw : Poly work) (hq : Poly clock) (hk : Poly scratch) :
    Poly (fun i => bitCount (seed i) (field i) (salt i) (row i) (addr i)
      (work i) (clock i) (scratch i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have po := ((((one.add hs).add hs).add hr).add ha).add hf
  have key := (hf.add hf).add hz
  have e := ((((Poly.const 3).add (po.add hs)).add (hw.add one)).add key).add hf
  have t := (((Poly.const 4).mul hq).add two).mul ((key.add hs).add two)
  have fixed := (((po.add hs).add (hw.add one)).add one).add hf
  exact (((fixed.add t).add ((two.mul hq).mul e)).add hk).add one

theorem direct_poly (hs : Poly seed) (hf : Poly field) (hz : Poly salt)
    (hr : Poly row) (ha : Poly addr) (hw : Poly work) :
    Poly (fun i => actionCost (seed i) (field i) (salt i) (row i) (addr i) (work i)) := by
  have po := (((Poly.const 1).add (hs.add hs)).add hr).add (ha.add hf)
  have e := ((((Poly.const 3).add (po.add hs)).add (hw.add (Poly.const 1))).add
    ((hf.add hf).add hz)).add hf
  have c := ((Poly.const 17).mul hs).add (Poly.const 15)
  exact (c.add (c.mul (localRate_poly po))).add (((Poly.const 34).mul e).add (Poly.const 33))

theorem charge_poly {port depth probes limit log : ℕ → ℕ}
    (hp : Poly port) (ha : Poly addr) (hw : Poly work) (hd : Poly depth)
    (hq : Poly probes) (hr : Poly limit) (hl : Poly (fun i => 2^log i)) :
    Poly (fun i => (charge (port i) (addr i) (work i) (depth i) (probes i) (limit i) (log i)).1) ∧
    Poly (fun i => (charge (port i) (addr i) (work i) (depth i) (probes i) (limit i) (log i)).2) := by
  have t := Routed.tokens_poly hw hd hq hr
  have one := Poly.const 1
  have a := (Poly.const 2).mul hl
  have c : Poly fun i => Routed.calls (work i) (depth i) (probes i) (limit i) (log i) :=
    (a.sub (g:=fun _ => 1)).mul (((Poly.const 10).mul t).add (Poly.const 7))
  have b : Poly log := hl.of_le fun _ => Nat.lt_two_pow_self.le
  obtain ⟨hash,bank⟩ := finite_coins c ha
  have price := (localRate_poly hp).add (flagRate_poly hq ((hp.add hw).add one))
  have slots := ((((Poly.const 23).add ((Poly.const 2).mul hp)).add
    ((Poly.const 3).mul (hw.add one))).add (Poly.const 5)).add (t.add one)
  have start := ((t.mul ((Poly.const 4).mul slots)).add b).add bank
  exact ⟨(start.add price).add ((c.add a).mul (price.add hash)),start.add (price.add hash)⟩

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse
