import StructPortPrice

/-! Disjoint wires for staging an address, a constant-zero bank,
unsplit and split database bits, reusable expression scratch and
spectators. The split payload is represented by its actual seed bits. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture Structural.Control
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 7000
variable {H : Type} {q a b c : ℕ}

abbrev Temp (q a b : ℕ) := Fin (3*routeBudget q a b+2)
abbrev Pin (q a b c : ℕ) :=
  Fin a ⊕ Val b ⊕ TableBits q a b ⊕ PartBits q a b ⊕ Temp q a b ⊕ Fin c
abbrev width (q a b c : ℕ) := Fintype.card (Pin q a b c)

def ix (q a b c : ℕ) : Pin q a b c ≃ Fin (width q a b c) := Fintype.equivFin _

theorem width_eq (q a b c : ℕ) :
    width q a b c = a+(1+b)+2*(q*(a+b+2))+(1+b)+(3*routeBudget q a b+2)+c := by
  simp only [width,Pin,PartBits,TableBits,Slot,Val,Temp,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  ring

def key (i : Fin a) : Pin q a b c := .inl i
def blank (i : Val b) : Pin q a b c := .inr (.inl i)
def tab (i : TableBits q a b) : Pin q a b c := .inr (.inr (.inl i))
def part (i : PartBits q a b) : Pin q a b c := .inr (.inr (.inr (.inl i)))
def tmp (i : Temp q a b) : Pin q a b c := .inr (.inr (.inr (.inr (.inl i))))
def rest (i : Fin c) : Pin q a b c := .inr (.inr (.inr (.inr (.inr i))))

abbrev TBits (q a b : ℕ) := TableBits q a b → Bool
abbrev PBits (q a b : ℕ) := PartBits q a b → Bool

def bit (u : Bits a) (v : Bits c) (t : TBits q a b) (s : PBits q a b) : Pin q a b c → Bool :=
  Sum.elim u (Sum.elim (fun _=>false) (Sum.elim t (Sum.elim s (Sum.elim (fun _=>false) v))))

def label (r : H) (u : Bits a) (v : Bits c) (t : TBits q a b) (s : PBits q a b) :
    Core H (width q a b c) := (r,bit u v t s ∘ (ix q a b c).symm)

theorem at_ix (r : H) (u : Bits a) (v : Bits c) (t : TBits q a b) (s : PBits q a b)
    (i : Pin q a b c) : (label r u v t s).2 (ix q a b c i) = bit u v t s i := by
  simp [label]

theorem put_part (r : H) (u : Bits a) (v : Bits c) (t : TBits q a b) (s : PBits q a b)
    (i : PartBits q a b) (d : Bool) :
    ((label r u v t s).1,Physical.HeaderGate.put (label r u v t s).2 (ix q a b c (part i)) d) =
      label r u v t (Function.update s i (s i ^^ d)) := by
  refine Prod.ext rfl ?_
  funext k
  obtain ⟨j,rfl⟩ := (ix q a b c).surjective k
  rcases j with j | (j | (j | (j | j)))
  all_goals simp only [Physical.HeaderGate.put,Function.update_apply,at_ix,part,bit,Equiv.apply_eq_iff_eq,Sum.elim_inl,Sum.elim_inr,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,ite_false]

theorem put_tab (r : H) (u : Bits a) (v : Bits c) (t : TBits q a b) (s : PBits q a b)
    (i : TableBits q a b) (d : Bool) :
    ((label r u v t s).1,Physical.HeaderGate.put (label r u v t s).2 (ix q a b c (tab i)) d) =
      label r u v (Function.update t i (t i ^^ d)) s := by
  refine Prod.ext rfl ?_
  funext k
  obtain ⟨j,rfl⟩ := (ix q a b c).surjective k
  rcases j with j | (j | (j | j))
  all_goals simp only [Physical.HeaderGate.put,Function.update_apply,at_ix,tab,bit,Equiv.apply_eq_iff_eq,Sum.elim_inl,Sum.elim_inr,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,ite_false]

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
