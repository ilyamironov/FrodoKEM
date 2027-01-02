import StructPort
import UniformTariff
import QAssembler
import Preservation

/-! Standalone token emission and primitive costs for controlled queries. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind QROM
open Frodo.KEM (Profile)
open PrivateCoins Assembly MatrixOracle.Fetch GHSFrodo Simulation
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n : ℕ} (h : Tape p) (T : Table p)

def stream (xs : List (Op p (w+1))) := Assembler.emit (w:=w) ⟨xs,[],[],0⟩

theorem parse_stream (xs : List (Op p (w+1))) :
    (parse w (stream xs)).boot = block xs := by rw [stream,Assembler.parse_emit];rfl

theorem stream_length (xs : List (Op p (w+1))) :
    (stream xs).length ≤ (3*w+6)*(xs.length+1) := Assembler.emit_le ⟨xs,[],[],0⟩

theorem parsed_control {A : Type} (e : Header p ≃ A × Bits n) (wide : 2 ≤ n)
    (c : Fin (w+1)) (op : Op p (w+1)) {q : A → Bits n} (ask : Reads e op h T q)
    (ψ : State (Register p (w+1))) (r : Header p) (u : Bits (w+1)) :
    gate h T (parse w (stream (controlled e wide c op))).boot ψ (r,u) =
      if u c then gate h T op.lower ψ (r,u) else ψ (r,u) := by
  rw [parse_stream]
  obtain ⟨⟨a,y⟩,rfl⟩ := e.symm.surjective r
  by_cases b : u c = true
  · have both := controlled_ok e wide c op ask a (wordXor y (q a)) u ψ
    have ref := ask a (wordXor y (q a)) u ψ
    rw [ite_eq_left b,wordXor_cancel] at both
    rw [wordXor_cancel] at ref
    rw [ite_eq_left b]
    exact both.trans ref.symm
  · have both := controlled_ok e wide c op ask a y u ψ
    rw [ite_eq_right b] at both ⊢
    exact both

theorem parsed_shared (c : Fin (w+1)) (ψ : State (Register p (w+1))) (r : Header p)
    (u : Bits (w+1)) :
    gate h T (parse w (stream (askShared p c))).boot ψ (r,u) =
      if u c then gate h T Op.shared.lower ψ (r,u) else ψ (r,u) := by
  rw [parse_stream,askShared]
  exact (sharedRouter p).parsed c .shared (shared_wide p) (shared_reads h T) ψ r u

theorem parsed_hash (c : Fin (w+1)) (ψ : State (Register p (w+1))) (r : Header p)
    (u : Bits (w+1)) :
    gate h T (parse w (stream (askHash p c))).boot ψ (r,u) =
      if u c then gate h T Op.privateHash.lower ψ (r,u) else ψ (r,u) := by
  rw [parse_stream,askHash]
  exact (hashRouter p).parsed c .privateHash (hash_wide p) (hash_reads h T) ψ r u

theorem route_phys (q : ℕ) (c : Fin w) (σ : Equiv.Perm (Header p)) :
    ((route c σ).map (Op.physical q)).sum = Fintype.card (Header p)*localRate (portWidth p) := by
  have aux (xs : List (Header p)) (π : Equiv.Perm (Header p)) :
      ((permute c xs π).map (Op.physical q)).sum = xs.length * localRate (portWidth p) := by
    induction xs generalizing π with
    | nil => simp [permute]
    | cons i xs ih =>
      rw [permute,List.map_append,List.sum_append,ih,List.length_cons,Nat.succ_mul]
      simp [Op.physical,Local.gates]
  rw [route,aux,Finset.length_toList,Finset.card_univ]

theorem controlled_physical {A : Type} (e : Header p ≃ A × Bits n) (wide : 2 ≤ n)
    (c : Fin w) (op : Op p w) (q : ℕ) :
    blockPhysical q (controlled e wide c op) =
      4*Fintype.card (Header p) * localRate (portWidth p) + 2*op.physical q + 1 := by
  simp only [blockPhysical,controlled,pass,List.map_append,List.sum_append,route_phys,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

variable (p : Profile) {width q : ℕ → ℕ} (c : ∀ i, Fin (width i+1))

theorem streams_poly (hw : Poly width) :
    Poly (fun i => (stream (askShared p (c i))).length) ∧
    Poly (fun i => (stream (askHash p (c i))).length) := by
  have bill (n : ℕ) := ((((Poly.const 3).mul hw).add (Poly.const 6))).mul
    (Poly.const (BitLinear.gates n+2+1))
  exact ⟨(bill (rowBits p)).of_le fun i => by simpa only [shared_length] using stream_length (askShared p (c i)),
    (bill (p.secBytes*8)).of_le fun i => by simpa only [hash_length] using stream_length (askHash p (c i))⟩

theorem physical_poly (hq : Poly q) :
    Poly (fun i => blockPhysical (q i) (askShared p (c i))) ∧
    Poly (fun i => blockPhysical (q i) (askHash p (c i))) := by
  have bank := (finite_coins hq (Poly.const (Figure5LimitedEncoding.bits p))).1
  simp only [shared_physical,hash_physical]
  exact ⟨Poly.const _,((Poly.const _).add ((Poly.const 2).mul
    (bank.of_le (fun i => UniformGate.hash_cost p (q i))))).add (Poly.const 1)⟩

end
end Frodo.Security.SeedOnly.UniformGate.StructPort
