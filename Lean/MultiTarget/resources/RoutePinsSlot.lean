import RoutePinsDef

/-! Exact projection of an arbitrary sparse slot into the marker inputs.
The empty-row case checks the prescribed dummy bits as well. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port)
open AddressWire.Install (Moves)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open Physical.Suffix (low high)
open RowCheck (tags unpack)
variable {p : Profile}
variable (f : Feed p → Bool)

def slotView := SynthScan.unpackSlot p (fun b => f (.slot b))

private theorem dg_present (x : Bits (addressWidth p)) (k : Fin (8*p.secBytes)) :
    bytes _ (SynthScan.decodeAddress p x).1 k =
      x (Fin.castAdd (8*p.secBytes+8*p.saltBytes) k) := by
  rw [SynthScan.decodeAddress,SynthScan.bytes_unpack]
  exact decode_low (m:=8*p.secBytes+8*p.saltBytes) x k

private theorem msg_present (x : Bits (addressWidth p)) (k : Fin (8*p.secBytes)) :
    bytes _ (SynthScan.decodeAddress p x).2.1 k =
      x (Fin.natAdd (8*p.secBytes) (Fin.castAdd (8*p.saltBytes) k)) := by
  rw [SynthScan.decodeAddress,SynthScan.bytes_unpack,decode_low]
  exact decode_high (n:=8*p.secBytes) (m:=8*p.secBytes+8*p.saltBytes) x _

private theorem salt_present (x : Bits (addressWidth p)) (k : Fin (8*p.saltBytes)) :
    bytes _ (SynthScan.decodeAddress p x).2.2 k =
      x (Fin.natAdd (8*p.secBytes) (Fin.natAdd (8*p.secBytes) k)) := by
  rw [SynthScan.decodeAddress,SynthScan.bytes_unpack,decode_high]
  exact decode_high (n:=8*p.secBytes) (m:=8*p.secBytes+8*p.saltBytes) x _

theorem rowDigest_eval (k : Fin (8*p.secBytes)) :
    (rowDigest p k).eval f = bytes _ (unpack p (slotView f)).1.2.2.1 k := by
  cases h : f (.slot (.inl ())) <;> cases hs : f (.slot (.inr (.inr (.inl ())))) <;>
    simp only [rowDigest,whenPresent,chooseBit,presentBit,rowAddr,Expr.eval,h,hs,slotView,
      SynthScan.unpackSlot,Bool.false_eq_true,ite_true,ite_false,unpack,dg_present]

theorem rowMessage_eval (k : Fin (8*p.secBytes)) :
    (rowMessage p k).eval f = bytes _ (unpack p (slotView f)).2.1 k := by
  cases h : f (.slot (.inl ())) <;> cases hs : f (.slot (.inr (.inr (.inl ())))) <;>
    simp only [rowMessage,whenPresent,chooseBit,presentBit,rowAddr,Expr.eval,h,hs,slotView,
      SynthScan.unpackSlot,Bool.false_eq_true,ite_true,ite_false,unpack,msg_present]

theorem rowSalt_eval (k : Fin (8*p.saltBytes)) :
    (rowSalt p k).eval f = bytes _ (unpack p (slotView f)).1.2.2.2 k := by
  cases h : f (.slot (.inl ())) <;> cases hs : f (.slot (.inr (.inr (.inl ())))) <;>
    simp only [rowSalt,whenPresent,chooseBit,presentBit,rowAddr,Expr.eval,h,hs,slotView,
      SynthScan.unpackSlot,Bool.false_eq_true,ite_true,ite_false,unpack,salt_present]

theorem live_eval :
    (presentBit p).eval f = (unpack p (slotView f)).1.1 ∧
    (seedBit p).eval f = (unpack p (slotView f)).1.2.1 := by
  cases h : f (.slot (.inl ())) <;> cases hs : f (.slot (.inr (.inr (.inl ())))) <;>
    simp only [seedBit,chooseBit,presentBit,Expr.eval,h,hs,slotView,
      SynthScan.unpackSlot,Bool.false_eq_true,ite_true,ite_false,unpack,and_self]

theorem tag_eval {a b : Line p} {dig : Fin (8*p.secBytes) → Line p}
    {s : Fin (8*p.saltBytes) → Line p} {z : RowCheck.TagData p}
    (ha : a.eval f = z.1) (hb : b.eval f = z.2.1)
    (hd : ∀ i, (dig i).eval f = bytes _ z.2.2.1 i)
    (hs : ∀ i, (s i).eval f = bytes _ z.2.2.2 i) (i : Fin (RowCheck.tagWidth p)) :
    (tagExpr a b dig s i).eval f = tags p z i := by
  change _ = concat ((fun _ : Fin 1 => z.1),
    concat ((fun _ : Fin 1 => z.2.1),concat (bytes _ z.2.2.1,bytes _ z.2.2.2))) i
  unfold tagExpr
  refine Fin.addCases (m:=1) (n:=1+(8*p.secBytes+8*p.saltBytes)) ?_ ?_ i
  · intro j; rw [Fin.addCases_left,low,ha]
  · intro j; rw [Fin.addCases_right,high]
    refine Fin.addCases (m:=1) (n:=8*p.secBytes+8*p.saltBytes) ?_ ?_ j
    · intro k; rw [Fin.addCases_left,low,hb]
    · intro k; rw [Fin.addCases_right,high]
      refine Fin.addCases (m:=8*p.secBytes) (n:=8*p.saltBytes) ?_ ?_ k
      · intro l; rw [Fin.addCases_left,low,hd]
      · intro l; rw [Fin.addCases_right,high,hs]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Route
