import RoutePackedPort

namespace Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open MatrixOracle.Fetch Source.Translate
open Figure5LimitedEncoding (bits)
open Physical.Suffix NormalForm.BitCircuit

abbrev signals (p : Profile) (a : ℕ) := bits p + (a + Route.extra (spill p))
abbrev panel (p : Profile) (a : ℕ) := spill p + signals p a

def entry (p : Profile) (a : ℕ) (x : Source.Frame p) : Register p (panel p a) :=
  ((divide p x).1,concat ((divide p x).2,fun _ => false))

def staged (x : Source.Frame p) : Measured.V p :=
  Measured.stage ((Source.view p 0).symm (x, fun _ => false))

theorem staged_eq (x : Source.Wires p w) :
    staged (Source.view p w x).1 = Measured.stage x := rfl

variable [LinearOrder (Derive p)] (cx : Address (Derive p) a)

def exit (x : Source.Frame p) : Register p (panel p a) :=
  let y := staged x
  (Route.head (Measured.tag p) y,concat (fun _ => false,concat (privateAddr p x.2.1,
    concat (wires (cx.encode y.1),Route.pad y.2.2.2.1 y.2.2.2.2))))

theorem entry_inj (p : Profile) (a : ℕ) : Function.Injective (entry p a) := by
  intro x y h
  simp only [entry,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  exact (divide p).injective (Prod.ext h.1 h.2.1)

theorem separated (x y : Source.Frame p) : entry p a x ≠ exit cx y := by
  intro h
  simp only [entry,exit,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  have bad := congrFun h.2.2 (Fin.natAdd (bits p) (Fin.natAdd a
    (Route.addr (spill p) (.inr (.inr 0)))))
  simp only [high,Route.pad,Function.comp_apply,Equiv.symm_apply_apply,
    Sum.elim_inr] at bad
  contradiction

theorem exit_inj : Function.Injective (exit cx) := by
  intro x y h
  simp only [exit,Route.head,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  refine Prod.ext h.1.1 (Prod.ext ((privateAddr p).injective h.2.2.1) ?_)
  refine Measured.parts (funext fun j => ?_) h.1.2.2
  have v := congrFun h.2.2.2.2 (Route.addr (spill p) (.inr (.inl j)))
  simp only [Route.pad,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] at v
  exact v

def boot := exchange (entry p a) (exit cx) Finset.univ.toList

theorem boot_ok (h : Tape p) (T : Table p) (x : Source.Frame p) :
    Pull h T (boot cx) (pad (entry p a x) false) (pad (exit cx x) false) :=
  exchanged h T _ _ (entry_inj p a) (exit_inj cx) (separated cx) _
    (Finset.nodup_toList _) x (by simp)

def bootCount (frame panel : ℕ) := 2^frame * (17*panel+15)

theorem boot_bound (t : ℕ) :
    let lim := bootCount (Source.frameWidth p) (panel p a)
    (boot cx).length ≤ lim+2 ∧
    blockPhysical t (boot cx) ≤ lim*localRate (portWidth p)+3 := by
  intro lim
  have card := Fintype.card_le_of_injective _ (Source.frameCode p).injective
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at card
  obtain ⟨len,time⟩ := exchange_bound (entry p a) (exit cx) Finset.univ.toList t
  rw [Finset.length_toList,Finset.card_univ] at len time
  exact ⟨len.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ card) _),
    time.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card)) _)⟩

end
end Frodo.Security.SeedOnly.UniformGate.BitSparse.Packed
