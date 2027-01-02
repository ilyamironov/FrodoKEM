import WidePrintBoot
import WidePrintField
import BitRowsPrint

/-! A key swap token generated from the current user cursor. Key bits
are copied directly. The finite control has no branch over public keys. -/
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
open Streaming.Box (Unary fieldTable fieldCost duplicate duplicateCost)
open Demand.Binary (keyWidth token_wires token_size encode left right key)
open BitRecord.Reply.Digest (Rows.at_user)

abbrev scope (Γ : Scope) (U : ℕ → ℕ) := nested Γ (fun n => 1*U n)

theorem valid {Γ : Scope} {U : ℕ → ℕ} {r : List ℕ} (hr : scope Γ U n r) :
    atReg 1 r < U n := by
  match r with
  | a::b::r =>
    have : a+b+1=1*U n := hr.2
    change b < U n
    omega
  | [] | [_] => contradiction

theorem slice (z : Packet p u c) (j : Fin u) :
    ((serial true z).drop (j.val*keyWidth p)).take (keyWidth p) = Demand.Binary.key (z.1.keys j) := by
  obtain ⟨ys,h⟩ := Streaming.serial_prefix true z
  have len : (sourceInput z.1.keys).length = u*keyWidth p := sourceInput_exact _
  have fit : j.val*keyWidth p+keyWidth p ≤ (sourceInput z.1.keys).length := by
    rw [len,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ j.isLt
  rw [h,List.drop_append_of_le_length (by omega : j.val*keyWidth p ≤ (sourceInput z.1.keys).length),
    List.take_append_of_le_length (by rw [List.length_drop];omega), BitRecord.Reply.Digest.Rows.at_user]

local instance : Nonempty (Pub p) := Fintype.card_pos_iff.mp (by rw [Storage.pub_card];exact pow_pos (by decide) _)

def publicKey (z : Packet p u c) (i : ℕ) : Pub p :=
  if h : i < u then z.1.keys ⟨i,h⟩ else Classical.arbitrary (Pub p)

variable {U C W : ℕ → ℕ} {d : ℕ} {Γ : Scope}

abbrev RowAt (p : Profile) (U C : ℕ → ℕ) (d : ℕ) (Γ : Scope) :=
  At p U C (d+2) (scope Γ U)

def keyRead (p : Profile) :=
  Streaming.Script.field (Counter.reg (input:=PacketBits p U C) (d:=d+2) 1) (keyWidth p)

def keySwap (p : Profile) : RowAt p U C d Γ
    (fun _ z r => [Demand.keyToken (publicKey z (atReg 1 r))]) where
  bits _ z r := left p ++ ((serial true z).drop ((atReg 1 r)*keyWidth p)).take (keyWidth p) ++ right p
  body := ((Streaming.Script.fixed (left p)).append (keyRead p)).append (.fixed (right p))
  ticks _ := 1
  clock := .fixed [true]
  spec _ z r h := by
    refine ⟨?_,le_rfl⟩
    rw [Demand.Binary.encode,List.flatMap_cons,List.flatMap_nil,List.append_nil,token_wires,
      publicKey,dite_eq_left (valid h)]
    exact congrArg (fun b => left p ++ b ++ right p) (slice z ⟨_,valid h⟩)

def keyPrice (p : Profile) (i R : ℕ) :=
  2*(23+2*portWidth p)+8+(duplicate (α:=Bool) 1).states+fieldTable (keyWidth p)+
    fieldCost i R (duplicateCost (R+1)+R) (keyWidth p)

theorem key_cost (i R : ℕ) :
    (keySwap (U:=U) (C:=C) (d:=d) (Γ:=Γ) p).meter i R ≤ keyPrice p i R := by
  have len := token_size (Demand.keyToken (p:=p) (Classical.arbitrary (Pub p)))
  rw [token_wires,List.length_append,List.length_append] at len
  let g := keyRead (U:=U) (C:=C) (d:=d) p
  have s : g.states = (duplicate (α:=Bool) 1).states + fieldTable (keyWidth p) := by
    unfold g keyRead
    rw [Streaming.Script.field_states]
    rfl
  have t : g.time i R = fieldCost i R (duplicateCost (R+1)+R) (keyWidth p) := rfl
  let l := Streaming.Script.fixed (input:=PacketBits p U C) (d:=d+2) (left p)
  let b := Streaming.Script.fixed (input:=PacketBits p U C) (d:=d+2) (right p)
  change ((l.append g).append b).states + 2 + (l.time i R + g.time i R + b.time i R) + 2 ≤ _
  rw [Streaming.Script.append_states,Streaming.Script.append_states,s,t]
  simp only [l,b,Streaming.Script.fixed_states,Streaming.Script.fixed_time,keyPrice]
  omega

end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print
