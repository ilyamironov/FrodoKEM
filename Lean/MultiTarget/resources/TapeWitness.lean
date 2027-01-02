import WidePort

/-! Extensionality bridge for reusing evaluation proofs at arbitrary oracle
tapes. The coefficient witness occurs only under an existential in Prop.
Its length is unrelated to the resources of an emitted script. The bridge
specifies every binary input, including addresses outside the encoding. -/
namespace Frodo.Security.SeedOnly.PrivateCoins
open Frodo Figure5Profile Figure5QuantumCPA Figure5LimitedEncoding
open Frodo.KEM (Profile)
open scoped Classical
open private QuantumLimitedTables.onto from SecurityProofs.Quantum.LimitedTables
open private Figure5LimitedEncoding.parts Figure5LimitedEncoding.outputBytes
  from SecurityProofs.Quantum.Figure5.LimitedEncoding
open UniformGate QuantumLimitedBitCost
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 7500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

private theorem realize {p : Profile} {X : Type} [Fintype X] (e : X ↪ Elem p)
    (f : X → Field p) :
    ∃ t, ∃ c : Coins p t, ∀ x, decode p (QuantumLimitedTables.read e c x) = f x := by
  have sz : (Finset.univ : Finset X).card ≤ 2*Fintype.card X := by
    rw [Finset.card_univ,two_mul]
    exact Nat.le_add_left _ _
  obtain ⟨c,hc⟩ := QuantumLimitedTables.onto e _ _ sz
    (fun a => (Figure5LimitedEncoding.parts p).symm (0,f a))
  refine ⟨Fintype.card X,c,fun x => ?_⟩
  have eq : QuantumLimitedTables.read e c x =
      (Figure5LimitedEncoding.parts p).symm (0,f x) := congrFun hc ⟨x,Finset.mem_univ _⟩
  rw [eq,decode,Equiv.apply_symm_apply]

private def key (p : Profile) : Bits (bits p) ↪ Elem p where
  toFun x := (basis p).equivFun.symm fun i => bit (x i)
  inj' := by
    intro x y h
    funext i
    exact bit.injective (congrFun ((basis p).equivFun.symm.injective h) i)

private theorem measured_answer {p : Profile} {q : ℕ} (c : Coins p q) (x : Bits (bits p)) :
    WidePort.answer c x =
      privateCode p (decode p (QuantumLimitedTables.read (key p) c x)) := by
  have hor := horner_correct (basis p) (key p x) (2*q) c
  rw [show (basis p).equivFun (key p x) = (fun i => bit (x i)) from
    (basis p).equivFun.apply_symm_apply _] at hor
  change _ = (basis p).equivFun (QuantumLimitedTables.read (key p) c x) at hor
  funext i
  have last := decode_last p ((basis p).equivFun (QuantumLimitedTables.read (key p) c x)) i
  rw [LinearEquiv.symm_apply_apply,← hor] at last
  rw [last]
  simp only [WidePort.answer,WidePort.machine,Horner.measured,Horner.sweep_eq,
    Bool.false_eq_true,ite_false,Horner.value,QROM.wordXor,Bool.false_xor]

theorem realizes_all {p : Profile} (h : Tape p) :
    ∃ t, ∃ c : Coins p t, eval c = h ∧ WidePort.answer c = WidePort.specification h := by
  let out := ((Figure5LimitedEncoding.outputBytes p).symm.trans
    (Equiv.piCongrRight fun _ => Figure5LimitedEncoding.bit.symm))
  obtain ⟨t,c,hc⟩ := realize (key p) (fun x => out.symm (WidePort.specification h x))
  have agree : WidePort.answer c = WidePort.specification h := by
    funext x
    rw [measured_answer,hc]
    exact out.apply_symm_apply _
  refine ⟨t,c,?_,agree⟩
  funext a
  apply (privateCode p).injective
  rw [← WidePort.answer_ok,agree,WidePort.specification,(privateAddr p).injective.extend_apply]
  rfl

end
end Frodo.Security.SeedOnly.PrivateCoins
