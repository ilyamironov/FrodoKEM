import AddressPrintBridge
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Figure5LimitedEncoding (bits)
open AddressWire.Binary (line encode natBits pinBits encode_append)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n d : ℕ} {W : ℕ → ℕ}
    {X : ℕ → Type} {input : ∀ i, X i → List Bool}
    {v : ∀ i, X i → List ℕ → ℕ}
open StructPort
variable {D : Type} {e : Header p ≃ D × UniformGate.Bits n} (f : Router e)
    (dst : ∀ i, X i → List ℕ → (Fin n ↪ Fin (W i+1)))
    (toDst : ∀ j, Counter input d (fun i x r => (dst i x r j).val))

/-! The profile contribution to the price is the number of
address pins, the number of reply pins, and the bit length of one
legacy token. Both occurrences of a reply index are charged. -/
open MatrixOracle.Demand.Binary (stride token_size encoded_size)

def replyFee (a s k R : ℕ) := 2 * loopFee s k R (a+1) + (12*a+14)

theorem reply_le (drive : Bool) (j : ReplyPin p)
    {pos : ∀ i, X i → List ℕ → Fin (W i+1)}
    (c : Counter input d (fun i x r => (pos i x r).val)) (i R s k : ℕ)
    (h : Bound c i R s k) :
    meter (replyPrint drive j (pos:=pos) c) i R ≤ replyFee (stride p) s k R := by
  have q := cursor_le c (List.replicate (stride p) true) i R s k h
  have u := cursor_le c (advance p) i R s k h
  have ha : (advance p).length = stride p := token_size _
  have hr : (reset p).length = stride p := token_size _
  have hl : (suffix drive j).length = 2*stride p := encoded_size _
  rw [List.length_replicate] at q
  rw [ha] at u
  rw [replyPrint,meter_congr,meter_append,meter_append,meter_fixed,unary,meter_congr,
    meter_append,meter_fixed,body]
  change _ + meter (((Script.fixed (reset p)).append (Script.cursor c (advance p))).append
    (Script.fixed (suffix drive j))) i R ≤ _
  rw [meter_append,meter_append,meter_fixed,meter_fixed]
  simp only [hr,hl,natBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  unfold replyFee
  omega

theorem single_le (j : Fin n) (i R s k : ℕ) (hc : ∀ j, Bound (toDst j) i R s k) :
    meter (single f dst toDst j) i R ≤ 3*replyFee (stride p) s k R := by
  have a := reply_le true (f.pin j) (pos:=fun i x r => dst i x r j) (toDst j) i R s k (hc j)
  have b := reply_le false (f.pin j) (pos:=fun i x r => dst i x r j) (toDst j) i R s k (hc j)
  unfold single
  rw [meter_congr,meter_append,meter_append]
  exact (Nat.add_le_add (Nat.add_le_add a b) a).trans_eq (by omega)

theorem sweep_le (js : List (Fin n)) (i R s k : ℕ) (hc : ∀ j, Bound (toDst j) i R s k) :
    meter (sweep f dst toDst js) i R ≤ js.length * (3*replyFee (stride p) s k R) + 2 := by
  induction js with
  | nil => rw [List.length_nil,Nat.zero_mul];exact le_rfl
  | cons j js ih =>
    rw [sweep,meter_congr,meter_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (single_le f dst toDst j i R s k hc) ih).trans_eq (by omega)

theorem exchange_le (i R s k : ℕ) (hc : ∀ j, Bound (toDst j) i R s k) :
    meter (exchange f dst toDst) i R ≤ n * (3*replyFee (stride p) s k R) + 2 := by
  have h := sweep_le f dst toDst (List.finRange _) i R s k hc
  rw [List.length_finRange] at h
  exact h

def lookupPrice (m n a s k R : ℕ) := 2*(n*(3*replyFee a s k R)+2) + price m s k R


theorem lookupT_le
    (src : ∀ i, X i → List ℕ → Fin (keyBits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))
    (dst : ∀ i, X i → List ℕ → (Fin (rowBits p) ↪ Fin (W i+1)))
    (toDst : ∀ j, Counter input d (fun i x r => (dst i x r j).val))
    (i R s k : ℕ)
    (hc : ∀ j, Bound (ctrl j) i R s k)
    (hd : ∀ j, Bound (toDst j) i R s k) :
    meter (lookupT (p:=p) src ctrl dst toDst) i R ≤
      lookupPrice (keyBits p) (rowBits p) (stride p) s k R := by
  have a := exchange_le (sharedRouter p) dst toDst i R s k hd
  have b := invokeT_le (p:=p) src ctrl i R s k hc
  unfold lookupT
  rw [meter_congr,meter_append,meter_append,lookupPrice]
  exact (Nat.add_le_add (Nat.add_le_add a b) a).trans_eq (by omega)


theorem lookupH_le
    (src : ∀ i, X i → List ℕ → Fin (bits p) → Fin (W i+1))
    (ctrl : ∀ j, Counter input d (fun i x r => (src i x r j).val))
    (dst : ∀ i, X i → List ℕ → (Fin (p.secBytes*8) ↪ Fin (W i+1)))
    (toDst : ∀ j, Counter input d (fun i x r => (dst i x r j).val))
    (i R s k : ℕ)
    (hc : ∀ j, Bound (ctrl j) i R s k)
    (hd : ∀ j, Bound (toDst j) i R s k) :
    meter (lookupH (p:=p) src ctrl dst toDst) i R ≤
      lookupPrice (bits p) (p.secBytes*8) (stride p) s k R := by
  have a := exchange_le (hashRouter p) dst toDst i R s k hd
  have b := invokeH_le (p:=p) src ctrl i R s k hc
  unfold lookupH
  rw [meter_congr,meter_append,meter_append,lookupPrice]
  exact (Nat.add_le_add (Nat.add_le_add a b) a).trans_eq (by omega)

variable {S K R N M A : ℕ → ℕ}

theorem lookup_poly (m : Poly M) (n : Poly N) (a : Poly A) (s : Poly S) (k : Poly K) (r : Poly R) :
    Poly fun i => lookupPrice (M i) (N i) (A i) (S i) (K i) (R i) := by
  have fee := ((Poly.const 2).mul (loop_poly s k r (a.add (Poly.const 1)))).add
    (((Poly.const 12).mul a).add (Poly.const 14))
  have x := (n.mul ((Poly.const 3).mul fee)).add (Poly.const 2)
  exact ((Poly.const 2).mul x).add (price_poly m s k r)

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Print
