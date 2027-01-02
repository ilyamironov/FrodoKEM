import AddressWireOps
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

/-! Static wiring into the ordinary register. Each indexed bus operation
is one existing local CNOT with distinct control and target and no ancilla. -/
open Physical.Suffix (low high)
open private WidePort.flipL WidePort.flipR from WidePortPins
open Physical.HeaderGate (Along)

abbrev extra (p : Profile) := keyBits p + bits p
abbrev width (p : Profile) (w : ℕ) := extra p + w

def pack (p : Profile) (w : ℕ) : Space p w ≃ Register p (width p w) where
  toFun x := (x.2.1, concat (concat x.1,x.2.2))
  invFun x :=
    let a := (concat (a:=extra p) (b:=w)).symm x.2
    (concat.symm a.1,x.1,a.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def raw : Pin p → Fin (extra p)
  | .inl j => Fin.castAdd (bits p) j
  | .inr j => Fin.natAdd (keyBits p) j

def wire (w : ℕ) (j : Pin p) := Fin.castAdd w (raw j)
def source (p : Profile) (i : Fin w) := Fin.natAdd (extra p) i

theorem apart (j : Pin p) (i : Fin w) : wire w j ≠ source p i :=
  Physical.Suffix.ne (raw j) i

def writeGate (i : Fin w) (j : Pin p) : Local (Header p) (width p w) :=
  .cx (source p i) (wire w j)

def readGate (j : Pin p) (i : Fin w) : Local (Header p) (width p w) :=
  .cx (wire w j) (source p i)

theorem send_gate (i : Fin w) (j : Pin p) :
    Along (pack p w) (send i j) (writeGate i j).run := by
  rw [writeGate,Local.run,dite_eq_left (apart j i).symm]
  intro s t eq x
  change t (Local.toggle _ (fun y => y.2 (source p i)) (pack p w x)) =
    s (put x.1 (x.2.2 i) j,x.2)
  rw [← eq]
  obtain ⟨⟨a,b⟩,c,d⟩ := x
  cases j <;> cases hb : d i <;>
    simp only [Local.toggle,pack,Equiv.coe_fn_mk,source,wire,raw,put,flipAt,high,hb,
      Bool.false_eq_true,ite_false,ite_true,WidePort.flipL,WidePort.flipR]

theorem receive_gate (j : Pin p) (i : Fin w) :
    Along (pack p w) (receive j i) (readGate j i).run := by
  rw [readGate,Local.run,dite_eq_left (apart j i)]
  intro s t eq x
  change t (Local.toggle _ (fun y => y.2 (wire w j)) (pack p w x)) =
    s (x.1,x.2.1,flipAt i (get x.1 j) x.2.2)
  rw [← eq]
  obtain ⟨⟨a,b⟩,c,d⟩ := x
  cases j <;>
    simp only [Local.toggle,pack,Equiv.coe_fn_mk,source,wire,raw,get,flipAt,low,high] <;>
    split <;> first | rfl | rw [WidePort.flipR]

theorem gate_cost (i : Fin w) (j : Pin p) :
    (writeGate i j).gates (portWidth p) = 1 ∧ (writeGate i j).scratch (portWidth p) = 0 ∧
    (readGate j i).gates (portWidth p) = 1 ∧ (readGate j i).scratch (portWidth p) = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem space_bound (p : Profile) (w : ℕ) :
    Storage.bits (Space p w) ≤ portWidth p + width p w := by
  unfold Storage.bits
  rw [Fintype.card_congr (pack p w)]
  exact UniformGate.width p _

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
