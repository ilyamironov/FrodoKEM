import WidePrintShape

/-! Work-wire addresses for a digest sample. The user index occurs in
two places, the location of the public key and the destination slice.
The latter is synthesized by a cursor over a single live register. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Physical.Suffix
open MatrixOracle.Packed
open Assembler (ins literal)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}
open UniformCircuit.Routine
open Streaming (Counter atReg)
open Streaming.Script (loopTime loopStates)
open Streaming.Box (Unary duplicate duplicateCost)
open Layer (fixed fixedCost loopCap)
open Demand.Binary (encoded_size)
variable {U C W : ℕ → ℕ} {d : ℕ} {Γ : Scope}

theorem combine {f g : Words p U C} {x : Layer d Γ f} {y : Layer d Γ g}
    {i R M N : ℕ} (a : x.meter i R ≤ M) (b : y.meter i R ≤ N) :
    (x.append y).meter i R ≤ M+N :=
  (Layer.append_meter x y i R).le.trans (Nat.add_le_add a b)

def units (p : Profile) (n : ℕ) := List.replicate n (literal (p:=p) .incA)

def times (p : Profile) (v : Unary W) (k : ℕ) :
    At p U C d Γ (fun n _ _ => units p (k*W n)) :=
  (Layer.loop v k (fixed [literal .incA])).congr (by
    intro n _ _ _
    rw [Streaming.Script.iterations_fixed,copies_single]
    rfl)

theorem times_cost (v : Unary W) (k i R : ℕ) :
    (times (U:=U) (C:=C) (d:=d) (Γ:=Γ) p v k).meter i R ≤
      loopCap v k i R (fixedCost p 1) :=
  Layer.loop_meter (d:=d) (Γ:=Γ) v k
    (fixed (u:=U) (c:=C) (p:=p) [literal .incA]) i R _ (Layer.fixed_meter _ _ _).le

theorem copies_units (p : Profile) (k m : ℕ) :
    Gen.copies k (Demand.Binary.encode (units p m)) =
      Demand.Binary.encode (units p (m*k)) := by
  induction k with
  | zero => simp [units,Gen.copies,Demand.Binary.encode]
  | succ k ih =>
    rw [show Gen.copies (k+1) (Demand.Binary.encode (units p m)) =
        Gen.copies k (Demand.Binary.encode (units p m)) ++ Demand.Binary.encode (units p m) by
          simp [Gen.copies,List.replicate_succ',List.flatten_append],
        ih,Nat.mul_succ]
    simp only [units,List.replicate_add,Demand.Binary.encode,List.flatMap_append]

def rowSkip (p : Profile) (v : Unary U) : RowAt p U C d Γ
    (fun _ _ r => units p (fieldWidth p*atReg 1 r)) where
  bits _ _ r := Gen.copies (atReg 1 r) (Demand.Binary.encode (units p (fieldWidth p)))
  body := Streaming.Script.printReg 1 _
  ticks n := fieldWidth p*U n
  clock := (Ticker.times v (fieldWidth p) (Ticker.const 1)).script.congr
    (by intros;rw [mul_one])
  spec _ _ _ h := by
    refine ⟨copies_units _ _ _,?_⟩
    rw [units,List.length_replicate]
    exact Nat.mul_le_mul_left _ (valid h).le

def skipPrice (p : Profile) (v : Unary U) (i R : ℕ) :=
  let L := fieldWidth p*(23+2*portWidth p)+1
  loopStates (duplicate (α:=Bool) 1).states L +
  loopTime (duplicateCost (R+1)+R) R L +
  (Ticker.times (d:=0) v (fieldWidth p) (Ticker.const 1)).cap i R

theorem skip_cost (v : Unary U) (i R : ℕ) :
    (rowSkip (C:=C) (d:=d) (Γ:=Γ) p v).meter i R ≤ skipPrice p v i R := by
  let b := Streaming.Script.fixed (input:=PacketBits p U C) (d:=d+2+2)
    (Demand.Binary.encode (units p (fieldWidth p)))
  let x := Streaming.Script.forCounter (Counter.reg (d:=d+2) 1) b
  let c := Ticker.times (d:=d+2) v (fieldWidth p) (Ticker.const 1)
  change x.states + c.script.states + x.time i R + c.script.time i R ≤ _
  rw [Nat.add_right_comm x.states,Nat.add_assoc (x.states+x.time i R)]
  refine Nat.add_le_add ?_ (c.bound i R)
  unfold x
  rw [Streaming.Script.forCounter_states,Streaming.Script.forCounter_time]
  simp only [b,Streaming.Script.fixed_states,Streaming.Script.fixed_time,encoded_size,
    units,List.length_replicate]
  exact le_rfl

def prefixMove (p : Profile) (v : Unary W) : At p U C d Γ (fun n _ _ => moves p (raw p (W n))) :=
  ((fixed (moves p (portWidth p))).append (times p v 1)).congr (by
    intro n _ _ _
    simp only [moves,raw,units,one_mul,List.replicate_add,List.append_assoc])

def prefixPrice (p : Profile) (v : Unary W) (i R : ℕ) :=
  fixedCost p (1+portWidth p) + loopCap v 1 i R (fixedCost p 1)

theorem prefix_cost (v : Unary W) (i R : ℕ) :
    (prefixMove (U:=U) (C:=C) (d:=d) (Γ:=Γ) p v).meter i R ≤ prefixPrice p v i R := by
  have a := (Layer.fixed_meter (u:=U) (c:=C) (d:=d) (Γ:=Γ) (moves p (portWidth p)) i R).le
  rw [moves,List.length_append,List.length_replicate] at a
  exact combine a (times_cost (U:=U) (C:=C) (d:=d) (Γ:=Γ) (p:=p) v 1 i R)

end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print
