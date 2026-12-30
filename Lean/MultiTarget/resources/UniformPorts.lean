import MonitorWork

/-! Two permanent ports with specified bit layouts. No circuit description
can supply a permutation of an exponentially large basis or an oracle
answer encoding. The tag of the public response occupies the first bit. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ}
open private Figure5LimitedEncoding.outputBytes Figure5LimitedEncoding.parts
  Figure5LimitedEncoding.pad_injective from SecurityProofs.Quantum.Figure5.LimitedEncoding
open private PrivateCoins.short from FiniteCoins

abbrev Bits (w : ℕ) := Fin w → Bool

def concat {a b : ℕ} : (Bits a × Bits b) ≃ Bits (a+b) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl _))

def pair {U V : Type} {a b : ℕ} (f : U ↪ Bits a) (g : V ↪ Bits b) :
    (U × V) ↪ Bits (a+b) :=
  ⟨fun x => concat (f x.1,g x.2),fun _ _ h => Prod.ext
    (f.injective (congrArg Prod.fst (concat.injective h)))
    (g.injective (congrArg Prod.snd (concat.injective h)))⟩

def tagged {U V : Type} {a b : ℕ} (f : U ↪ Bits a) (g : V ↪ Bits b) :
    (U ⊕ V) ↪ Bits (1+(a+b)) where
  toFun
    | .inl x => concat ((fun _ => false),concat (f x,fun _ => false))
    | .inr y => concat ((fun _ => true),concat ((fun _ => false),g y))
  inj' := by
    rintro (x|x) (y|y) h <;> simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq] at h
    · exact congrArg Sum.inl (f.injective h.2.1)
    · exact Bool.false_ne_true (congrFun h.1 0) |>.elim
    · exact Bool.false_ne_true (congrFun h.1 0).symm |>.elim
    · exact congrArg Sum.inr (g.injective h.2.2)

def bytes (n : ℕ) : Ietf.Bytes n ↪ Bits (8*n) where
  toFun x := fun i => (Figure5Wire.field x)[i.val]'(by rw [Figure5Wire.field_length]; exact i.isLt)
  inj' := by
    intro x y h
    apply Figure5Wire.field_inj n
    apply List.ext_getElem (by simp)
    intro i hi _
    exact congrFun h ⟨i, by simpa using hi⟩

def privateAddr (p : Profile) : Figure5QuantumCPA.Addr p ↪ Bits (Figure5LimitedEncoding.bits p) :=
  ⟨fun a i => Figure5LimitedEncoding.pad (serialized p a) i,by
    intro x y h
    exact serialized_injective p (Figure5LimitedEncoding.pad_injective _ (PrivateCoins.short p x)
      (PrivateCoins.short p y)  (fun i => congrFun h i))⟩

def privateCode (p : Profile) : Field p ↪ Bits (p.secBytes*8) :=
  ((Figure5LimitedEncoding.outputBytes p).symm.trans
    (Equiv.piCongrRight fun _ => Figure5LimitedEncoding.bit.symm)).toEmbedding

open AdaptiveNoise
abbrev rowBits (p : Profile) := 1 + (8*(2*Fintype.card (slots p.n .key)) +
  8*(2*Fintype.card (slots p.n .enc)))
abbrev keyBits (p : Profile) := 1+(8*p.seedSEBytes+8*p.seedSEBytes)

def publicAddr (p : Profile) : Shared.Address p ↪ Bits (keyBits p) := tagged (bytes _) (bytes _)
def publicCode (p : Profile) : Shared.Answer p ↪ Bits (rowBits p) := tagged (bytes _) (bytes _)

abbrev PortT (p : Profile) := Shared.Address p × Bits (rowBits p)
abbrev PortH (p : Profile) := Figure5QuantumCPA.Addr p × Bits (p.secBytes*8)
abbrev Header (p : Profile) := PortT p × PortH p
abbrev Register (p : Profile) (w : ℕ) := Header p × Bits w

def portWidth (p : Profile) :=
  (keyBits p + rowBits p) + (Figure5LimitedEncoding.bits p + p.secBytes*8)

def portCode (p : Profile) : Header p ↪ Bits (portWidth p) :=
  pair (pair (publicAddr p) (Function.Embedding.refl _)) (pair (privateAddr p) (Function.Embedding.refl _))

def binary (p : Profile) (w : ℕ) : Register p w ↪ Bits (portWidth p+w) :=
  pair (portCode p) (Function.Embedding.refl _)

def viewT (p : Profile) (w : ℕ) :
    Register p w ≃ QROM.Basis (Shared.Address p) (PortH p × Bits w) (rowBits p) where
  toFun x := (x.1.1.1,x.1.1.2,x.1.2,x.2)
  invFun x := (((x.1,x.2.1),x.2.2.1),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def viewH (p : Profile) (w : ℕ) :
    Register p w ≃ QROM.Basis (Figure5QuantumCPA.Addr p) (PortT p × Bits w) (p.secBytes*8) where
  toFun x := (x.1.2.1,x.1.2.2,x.1.1,x.2)
  invFun x := ((x.2.2.1,x.1,x.2.1),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def expand (p : Profile) (w : ℕ) : Shared.Circuit p (Register p w) :=
  .lookup (H:=PortH p × Bits w) (b:=rowBits p) (viewT p w) (publicCode p)

def hash (p : Profile) (w : ℕ) : Program p (Register p w) :=
  .lookup (R:=PortT p × Bits w) (w:=p.secBytes*8) (viewH p w) (privateCode p)

theorem width (p : Profile) (w : ℕ) : Storage.bits (Register p w) ≤ portWidth p + w := by
  apply Nat.clog_le_of_le_pow
  have b := Fintype.card_le_of_injective _ (binary p w).injective
  simpa only [Bits, Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using b

end
end Frodo.Security.SeedOnly.UniformGate
