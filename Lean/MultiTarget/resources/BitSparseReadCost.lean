import BitSparseRead
import BitSparseCost

/-! # Costs of the staged query and its wrapper

All primitive inequalities hold for the actual lists of instructions,
including the inverse of a supplied staging circuit. The independent
variables count bits, calls and occupied entries.
-/
namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Read
open Frodo Figure5Profile QuantumPuncture QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open Simulation PrivateCoins Assembly Physical StructPort
open Figure5LimitedEncoding (bits)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

def memory (q key seed addr field work records scratch : ℕ) :=
  let n := q+2
  let bank := key+(1+seed)+2*(n*(key+seed+2))+(1+seed)+(3*routeBudget n key seed+2)+
    (seed+(seed+3))
  bank + (addr+(work+1)) + (field+records+scratch)

def count (q key seed field : ℕ) :=
  156*routeBudget (q+2) key seed + 69*seed + 4*field + 6

def price (q key seed field port addr calls : ℕ) :=
  156*routeBudget (q+2) key seed + 2*((34*seed+1)*localRate port) + seed + 2 +
    (4*field + 2*queryWork calls addr + 1)

theorem wires_eq (p : Profile) (w a q H k : ℕ) :
    wires p w a q H k =
      memory q a (8*p.seedSEBytes) (bits p) (8*p.secBytes) w (H*entryWidth p w) k := by
  unfold wires Measured.width Measured.bankSize Route.wiresUsed tail memory
  rw [Route.width_eq]

private theorem linear (p : Profile) :
    BitLinear.gates (p.secBytes*8) = 4*(8*p.secBytes) := by
  unfold BitLinear.gates
  omega

theorem code_length (p : Profile) (w a q H k : ℕ) :
    (code p w a q H k).length ≤ count q a (8*p.seedSEBytes) (8*p.secBytes) := by
  rw [code,Placement.length_lift,Measured.program,Measured.ops,Placement.length_lift]
  have h := Route.query_length p q a (8*p.seedSEBytes)
  rw [linear] at h
  exact h

theorem code_price (p : Profile) (w a q H k d : ℕ) :
    blockPhysical d (code p w a q H k) ≤
      price q a (8*p.seedSEBytes) (8*p.secBytes) (portWidth p) (bits p) d := by
  rw [code,Placement.physical_lift,Measured.program,Measured.ops,Placement.physical_lift]
  refine (Route.query_price p q a (8*p.seedSEBytes) d).trans (Nat.add_le_add_left ?_ _)
  rw [hash_physical,linear]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (UniformGate.hash_cost p d)) _) _

theorem full_price (p : Profile) (w a q H k d : ℕ) (pre : Routed.Ops p (wires p w a q H k)) :
    let seq := pre ++ code p w a q H k ++ daggerBlock pre
    (Placement.tokens seq).length ≤
      (3*wires p w a q H k+6)*(2*pre.length + count q a (8*p.seedSEBytes) (8*p.secBytes) + 1) ∧
    blockPhysical d seq ≤ 2*blockPhysical d pre +
      price q a (8*p.seedSEBytes) (8*p.secBytes) (portWidth p) (bits p) d := by
  intro seq
  constructor
  · refine (Placement.tokens_le seq).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_))
    have := code_length p w a q H k
    simp only [seq,List.length_append,daggerBlock,List.length_map,List.length_reverse]
    omega
  · have h := code_price p w a q H k d
    have e := dagger_cost d pre
    simp only [seq,blockPhysical,List.map_append,List.sum_append] at h e ⊢
    omega

theorem polynomial {q key seed field port addr calls work records scratch : ℕ → ℕ}
    (hq : Poly q) (hk : Poly key) (hs : Poly seed) (hf : Poly field) (hp : Poly port)
    (ha : Poly addr) (hc : Poly calls) (hw : Poly work) (hr : Poly records) (hx : Poly scratch) :
    Poly (fun i => memory (q i) (key i) (seed i) (addr i) (field i) (work i)
      (records i) (scratch i)) ∧
    Poly (fun i => count (q i) (key i) (seed i) (field i)) ∧
    Poly (fun i => price (q i) (key i) (seed i) (field i) (port i) (addr i) (calls i)) := by
  have one := Poly.const 1
  have two := Poly.const 2
  have n := hq.add two
  have rt := Simulation.routing n hk hs
  have slots := two.mul (n.mul ((hk.add hs).add two))
  have half := ((hk.add (one.add hs)).add slots).add (one.add hs)
  have bank := (half.add (((Poly.const 3).mul rt).add two)).add (hs.add (hs.add (Poly.const 3)))
  have space := (bank.add (ha.add (hw.add one))).add ((hf.add hr).add hx)
  have op := (Poly.const 156).mul rt
  have ctrl := (Poly.const 4).mul hf
  have dc := two.mul ((((Poly.const 34).mul hs).add one).mul (localRate_poly hp))
  have priv := (ctrl.add (two.mul (finite_coins hc ha).1)).add one
  exact ⟨space, ((op.add ((Poly.const 69).mul hs)).add ctrl).add (Poly.const 6),
    (((op.add dc).add hs).add two).add priv⟩

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Read
