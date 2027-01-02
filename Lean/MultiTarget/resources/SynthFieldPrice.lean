import SynthFieldSelection
import SynthFieldOperand

/-! The generic port expansion factor is unnecessary for these blocks.
Every emitted operation is a local primitive with zero local scratch.
Even after conversion to the wide register, each instruction contributes
one operation and one unit to the primitive tariff. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly Structural.Control
open Physical QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n m a u w d k q : ℕ}

def Primitive (xs : List (Op p n)) :=
  ∀ g ∈ xs, ∃ l, g = Op.localGate l ∧ StructExpr.simple l

namespace Primitive

theorem nil : Primitive ([] : List (Op p n)) := by
  intro g hg; cases hg

theorem append {xs ys : List (Op p n)} (a : Primitive xs) (b : Primitive ys) :
    Primitive (xs ++ ys) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

theorem wire (e : Fin m ↪ Fin n) (l : Local (Header p) m) (h : StructExpr.simple l) :
    StructExpr.simple (Placement.wire e l) := by
  cases l <;> exact h

theorem lift (e : Fin m ↪ Fin n) {xs : List (Op p m)} (a : Primitive xs) :
    Primitive (Placement.lift e xs) := by
  intro g hg
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  obtain ⟨l,rfl,hl⟩ := a b hb
  exact ⟨Placement.wire e l,rfl,wire e l hl⟩

theorem of_local (gs : List (Local (Header p) n))
    (ok : ∀ g ∈ gs, StructExpr.simple g) :
    Primitive (gs.map (Op.localGate (p:=p))) := by
  intro g hg
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hg
  exact ⟨l,rfl,ok l hl⟩

theorem code (p : Profile) (f : BitRecord.Format m n) (i : Fin d) :
    Primitive ((BitRecord.code (Header p) f i).map (Op.localGate (p:=p))) :=
  of_local _ (BitRecord.simple (Header p) f i)

theorem one (g : Local (Header p) n) (h : StructExpr.simple g) :
    Wide.one g = [Op.localGate (Placement.wire (Wide.pin p n) g)] := by
  have hh := (h 0).2
  cases g <;> first | rfl | simp [Local.scratch] at hh

theorem widen {xs : List (Op p n)} (ok : Primitive xs) :
    Wide.emit xs = Placement.lift (Wide.pin p n) xs := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    obtain ⟨l,rfl,hl⟩ := ok g List.mem_cons_self
    have h := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    rw [Wide.emit,List.flatMap_cons,←Wide.emit,h,Wide.localPart,one l hl]
    rfl

theorem tariff {xs : List (Op p n)} (ok : Primitive xs) (fee : ℕ) :
    blockPhysical fee xs = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    obtain ⟨l,rfl,hl⟩ := ok g List.mem_cons_self
    have h := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    unfold blockPhysical at h ⊢
    rw [List.map_cons,List.sum_cons,List.length_cons,Op.physical,(hl _).1]
    omega

theorem bound {xs : List (Op p n)} (ok : Primitive xs) {g : ℕ} (h : xs.length ≤ g)
    (fee : ℕ) :
    (Wide.emit xs).length ≤ g ∧ blockPhysical fee (Wide.emit xs) = xs.length+1 := by
  rw [widen ok,Placement.length_lift,Placement.physical_lift,tariff ok]
  exact ⟨h,rfl⟩

end Primitive

theorem endpoint_price (p : Profile) (w q k : ℕ) (hk : need p w ≤ k) (y : Field p)
    (fee : ℕ) :
    let xs := (endpointPlan p w q k hk y).ops
    (Wide.emit xs).length ≤ BitRecord.gateBound (1+8*p.secBytes) ∧
    blockPhysical fee (Wide.emit xs) = xs.length+1 := by
  apply Primitive.bound
  · exact Primitive.lift _ (Primitive.code p _ _)
  · exact (resources p (tableWidth p (addressWidth p) (2*(q+q))) (2*q*entryWidth p w)
      (BitRecord.lit (m:=Source.Translate.width p w) (stamp (Classical.arbitrary _) y))
      (reply_room q hk) fee).1

theorem save_price (p : Profile) (w q k : ℕ) (hk : need p w ≤ k) (le : d ≤ 2*q)
    (j fee : ℕ) :
    let xs := (savePlan p w q k hk le j).ops
    (Wide.emit xs).length ≤ BitRecord.gateBound (entryWidth p w) ∧
    blockPhysical fee (Wide.emit xs) = xs.length+1 := by
  simp only [savePlan,record]
  split
  next hj =>
    apply Primitive.bound
    · exact Primitive.lift _ (Primitive.code p _ _)
    · exact (BitRecord.reply_budget p w (addressWidth p) (2*(q+q))
        (Fin.castLE le ⟨j,hj⟩) (room q hk) fee).1
  next => exact Primitive.bound Primitive.nil (Nat.zero_le _) fee

theorem selection_price (p : Profile) (w q k : ℕ) (hk : need p w ≤ k) (le : d ≤ 2*q)
    (j : ℕ) (a : Option (Derive p)) (fee : ℕ) :
    let xs := (selectionPlan p w q k hk le j a).ops
    (Wide.emit xs).length ≤ BitRecord.gateBound (entryWidth p w) ∧
    blockPhysical fee (Wide.emit xs) = xs.length+1 := by
  simp only [selectionPlan,write]
  split
  next hj =>
    apply Primitive.bound
    · exact Primitive.lift _ (Primitive.code p _ _)
    · exact (BitRecord.resources p (Source.Translate.width p w)
        (tableWidth p (addressWidth p) (2*(q+q))) (constant p w (.inl (.inr a)))
        (Fin.castLE le ⟨j,hj⟩) (room q hk) fee).1
  next => exact Primitive.bound Primitive.nil (Nat.zero_le _) fee

theorem operand_primitive (p : Profile) (b : Bits m) (n a u : ℕ)
    (hk : BitRecord.aux (1+m) ≤ k) : Primitive (Operand.circuit p b n a u hk) := by
  have hl : Primitive (Operand.load p b n a u k) := Primitive.of_local _
    ((Operand.layer b n (Operand.suffixSize m a u k)).primitive (Header p))
  exact hl.append ((Primitive.lift _ (Primitive.code p (Operand.diagram m n) (0 : Fin 1))).append hl)

theorem operand_price (p : Profile) (b : Bits m) (n a u fee : ℕ)
    (hk : BitRecord.aux (1+m) ≤ k) :
    let xs := Operand.circuit p b n a u hk
    (Wide.emit xs).length ≤ 2*(78*(5*m+3)) + 78*(11*(1+m)+6) ∧
    blockPhysical fee (Wide.emit xs) = xs.length+1 :=
  Primitive.bound (operand_primitive p b n a u hk) (Operand.budget p b n a u fee hk).1 fee

end
end Frodo.Security.SeedOnly.UniformGate.SynthField
