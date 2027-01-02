import StructPortWalsh

/-! Compile a single seed-cell decompression from two Walsh layers and
a Toffoli ladder on the presence bit. The ladder workspace is restored. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
open QuantumPuncture QuantumSparseHadamard Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 5500
variable {H : Type} {n b : ℕ}

structure Wires (b n : ℕ) where
  bit : Fin b → Fin n
  temp : Fin b → Fin n
  one : Fin n
  flag : Fin n
  apart : Physical.HeaderGate.Apart bit temp one flag

variable (a : Wires b n)

def setFlag (x : Core H n) : Core H n := (x.1, Physical.HeaderGate.put x.2 a.flag true)

structure Layout (E : Option (Word b) → Core H n) : Prop where
  present : ∀ y, (E (some y)).2 a.flag = true
  ons : ∀ i, (E i).2 a.one = true
  free : ∀ i j, (E i).2 (a.temp j) = false
  data : Line a.bit (fun y => E (some y))
  empty : E none = setFlag a (E (some (zero b)))

variable {a} {E : Option (Word b) → Core H n}

theorem Layout.absent (l : Layout a E) : (E none).2 a.flag = false := by
  rw [l.empty]
  simp [setFlag,l.present]

theorem Layout.digits (l : Layout a E) (y : Word b) :
    (E (some y)).2 ∘ a.bit = Cell.digits y := funext (l.data.get y)

def exchange (H : Type) (a : Wires b n) :=
  Physical.HeaderGate.ladder H a.bit a.temp a.one a.flag (digits (zero b))

theorem toggled (l : Layout a E) (i : Option (Word b)) :
    Physical.HeaderGate.Runs (exchange H a) (E i)
      (E (Equiv.swap none (some (zero b)) i)) := by
  have e := Physical.HeaderGate.ladder_run (E i).1 (E i).2 a.bit a.temp a.one a.flag
    (digits (zero b)) a.apart (l.free i)
  rw [l.ons,Bool.true_and] at e
  cases i with
  | none =>
    have z : (E none).2 ∘ a.bit = digits (zero b) := by
      rw [l.empty,←l.digits]
      funext j
      exact Physical.HeaderGate.other _ _ (a.apart.tf j).symm
    rw [z,decide_eq_true rfl] at e
    rw [Equiv.swap_apply_left]
    have cancel : setFlag a (E none) = E (some (zero b)) := by rw [l.empty];simp [setFlag]
    exact e.trans cancel
  | some y =>
    rw [l.digits] at e
    by_cases eq : y = zero b
    · subst y
      rw [decide_eq_true rfl] at e
      rw [Equiv.swap_apply_right,l.empty]
      exact e
    · rw [decide_eq_false (show digits y ≠ digits (zero b) from fun h => eq (digits_inj b h)),Physical.HeaderGate.put_off] at e
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (mt Option.some.inj eq)]
      exact e

variable [Fintype H]

theorem exchange_ok (l : Layout a E) (s : State (Core H n)) (i : Option (Word b)) :
    chain ((exchange H a).map Physical.HeaderGate.Atom.lower) s (E i) =
      s (E (Equiv.swap none (some (zero b)) i)) := by
  have eq (xs : List (Physical.HeaderGate.Atom H n)) :
      chain (xs.map Physical.HeaderGate.Atom.lower) s = Physical.HeaderGate.eval xs s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih => exact ih _
  rw [eq]
  have g := (toggled l (Equiv.swap none (some (zero b)) i)).pull s
  simp only [Equiv.swap_apply_self] at g
  exact g

theorem enabled (l : Layout a E) (s : State (Core H n)) (i : Option (Word b)) :
    chain (layerOps H a.flag a.bit) s (E i) =
      enabledLayer (tensor b) (fun j => s (E j)) i := by
  cases i with
  | none => exact layer_off _ _ a.apart.tf _ l.absent _
  | some x => exact layer_on _ _ a.apart.tf _ l.data l.present _ x

def decompress (H : Type) (a : Wires b n) :=
  layerOps H a.flag a.bit ++ (exchange H a).map Physical.HeaderGate.Atom.lower ++
    layerOps H a.flag a.bit

theorem decompress_ok (l : Layout a E) (s : State (Core H n)) (i : Option (Word b)) :
    chain (decompress H a) s (E i) = SparseDB.decompressBits b (fun j => s (E j)) i := by
  rw [decompress,chain_cat,chain_cat,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,enabled l]
  simp only [exchange_ok l,enabled l]
  rfl

omit [Fintype H] in
theorem decompress_length (a : Wires b n) : (decompress H a).length ≤ 34*b+1 := by
  rw [decompress,List.length_append,List.length_append,List.length_map,layer_length]
  have bound := Physical.HeaderGate.ladder_size H a.bit a.temp a.one a.flag (digits (zero b))
  unfold exchange
  omega

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
