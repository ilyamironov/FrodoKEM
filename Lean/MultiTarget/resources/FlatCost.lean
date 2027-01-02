import FlatCode
import FlatSweep
import FlatAtoms

/-! Both the physical tariff and the tape length are linear in the
allocated history size. The record block itself issues no queries. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control AddressWire.Install
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

open private atom control_atoms record_atoms from FlatAtoms

/- An elementary instruction needs at most three gates after one control
   is attached. The generic bound also supports controlled rotations. -/
private theorem control_len (l : List (Local (Header p) n)) (h : ∀ g ∈ l, atom p g) :
    (compileAll l).length ≤ 3*l.length := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih =>
    have h₀ := h g List.mem_cons_self
    have h₁ : (Structural.Control.compile g).length ≤ 3 := by
      cases g with
      | x | cx => exact Nat.le_of_lt (by decide : 1 < 3)
      | ccx a b i =>
        change a ≠ i ∧ b ≠ i ∧ a ≠ b at h₀
        rw [Structural.Control.compile,ite_eq_left h₀]
        exact le_rfl
      | _ => exact False.elim h₀
    have h₂ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [compileAll,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add h₂ h₁

section
open SelectWrite (Board)
variable (B : Board n m b d) (p : Profile) (f : Format m b)

theorem one_length (i : Fin d) :
    (one B p f i).length ≤ 9 * BitRecord.gateBound b := by
  rw [one,List.length_map,UniformGate.Placement.length_lift,List.length_map]
  have h := record_atoms p f i
  have c := control_len _ (control_atoms _ h)
  have r := (control_len _ h).trans (Nat.mul_le_mul_left 3
    (record_budget (Header p) f i (portWidth p)).1)
  rw [show (9 : ℕ) = 3*3 from rfl,Nat.mul_assoc]
  exact c.trans (Nat.mul_le_mul_left 3 r)

theorem program_length :
    (program B p f).length ≤ d*(9*BitRecord.gateBound b) := by
  have bound (l : List (Fin d)) :
      (l.flatMap (one B p f)).length ≤ l.length*(9*BitRecord.gateBound b) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (one_length B p f i)
  simpa only [program,List.length_finRange] using bound (List.finRange d)

end

open private Feed.private_add Feed.shared_add from FeedScanCost
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "M" => 2*(Q+Q)+2
attribute [local irreducible] placeWidth AddressWire.Bridge.exchange pool

def writeGates := 2*Q * (9 * BitRecord.gateBound (Physical.entryWidth p W))

omit hu hc in
theorem write_poly : Poly (writeGates a) := by
  have k := Poly.const 1
  have hw := UniformCircuit.Routine.Streaming.unary_poly a.widthGen
  have he : Poly (fun n => Physical.entryWidth p (widths n)) :=
    k.add ((k.add (((Poly.const _).add (hw.add k)).add (Poly.const _))).add (Poly.const _))
  exact ((Poly.const 2).mul a.uniform.polynomial).mul ((Poly.const 9).mul (SynthField.record_poly he))

theorem write_cost (fee : ℕ) :
    (write a sz j).length ≤ writeGates a j ∧
    AddressWire.charge fee (write a sz j) ≤ writeGates a j := by
  rw [write_charge]
  suffices (write a sz j).length ≤ writeGates a j from ⟨this,this⟩
  rw [write,lift_length]
  exact program_length (SelectWrite.place a sz j).board p
    (BitRecord.selectionFormat (Classical.arbitrary (Field p)) W)

variable {t : ℕ} (coin : Coins p t)

theorem write_queries :
    (AddressWire.run (write a sz j)).calls = 0 ∧
    (AddressWire.compile coin (write a sz j)).queries = 0 :=
  elementary_queries _ (write_elementary a sz j) coin

theorem queries :
    (AddressWire.run (code a sz j z)).calls = 4*U ∧
    (AddressWire.compile coin (code a sz j z)).queries = 4*M := by
  obtain ⟨pc,ps⟩ := Spread.prepare_queries a sz j z coin
  obtain ⟨wc,ws⟩ := write_queries a sz j coin
  obtain ⟨uc,us⟩ := Spread.unprepare_queries a sz j z coin
  rw [code,Feed.private_add,Feed.private_add,Feed.shared_add,Feed.shared_add,pc,ps,wc,ws,uc,us]
  constructor <;> omega

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route.Flat
