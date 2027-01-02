import PublicDirectory

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open UniformCircuit.Routine.Streaming
open Source.Adaptive
open Expr (K)
namespace Series
open SynthReader.Selector (Phase)
variable {q : ℕ}

private def shape (q : ℕ) :
    Key q ≃ Unit ⊕ (Selector.Point q × Bool) ⊕ Fin (q+q+1) ⊕ Fin (q+q+1) ⊕ Fin (q+q+1) where
  toFun
    | .start => .inl ()
    | .tick b j back => .inr (.inl ((b,j),back))
    | .prepare j => .inr (.inr (.inl j))
    | .address j => .inr (.inr (.inr (.inl j)))
    | .decision j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl _ => .start
    | .inr (.inl ((b,j),back)) => .tick b j back
    | .inr (.inr (.inl j)) => .prepare j
    | .inr (.inr (.inr (.inl j))) => .address j
    | .inr (.inr (.inr (.inr j))) => .decision j
  left_inv k := by cases k <;> rfl
  right_inv y := by rcases y with _|⟨⟨_,_⟩,_⟩|_|_|_ <;> rfl

theorem keys_nodup (q : ℕ) : (keys q).Nodup := by
  let _ : Fintype (Key q) := Fintype.ofEquiv _ (shape q).symm
  have full : (keys q).toFinset = Finset.univ := by
    ext k
    simp [mem_keys]
  have card : Fintype.card (Selector.Point q) = SynthReader.Selector.count q := by
    rw [Fintype.card_congr (SynthReader.Selector.address q),Fintype.card_fin]
  change (↑(keys q) : Multiset (Key q)).Nodup
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  change (keys q).toFinset.card = (keys q).length
  rw [full,Finset.card_univ,keys_length,Fintype.card_congr (shape q)]
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at card ⊢
  omega

namespace Access
def unary (n : ℕ) (tail : List Bool) := List.replicate n true ++ false :: tail

theorem unary_eq {n m : ℕ} {a b : List Bool} :
    unary n a = unary m b ↔ n = m ∧ a = b := by
  induction n generalizing m with
  | zero => cases m <;> simp [unary,List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [unary,List.replicate_succ]
    | succ m =>
      change (true :: unary n a) = (true :: unary m b) ↔ _
      simp [ih]

def phase : Phase q → List Bool
  | .inl _ => [false]
  | .inr (.inl j) => true :: false :: unary j.val []
  | .inr (.inr j) => true :: true :: unary j.val []

theorem phase_inj : Function.Injective (phase (q:=q)) := by
  intro b c h
  rcases b with a|a|a <;> rcases c with d|d|d <;>
    simp [phase,unary_eq,Fin.ext_iff] at h ⊢
  all_goals assumption

def code : Key q → List Bool
  | .start => [false,false,false]
  | .tick b j back => false :: false :: true :: back :: unary j.val (phase b)
  | .prepare j => false :: true :: false :: unary j.val []
  | .address j => false :: true :: true :: unary j.val []
  | .decision j => true :: false :: false :: unary j.val []

theorem code_inj : Function.Injective (code (q:=q)) := by
  intro k m h
  cases k <;> cases m <;>
    simp [code,unary_eq,Fin.ext_iff,phase_inj.eq_iff] at h ⊢
  all_goals tauto

def width (q : ℕ) := 6*q+8

theorem code_length (k : Key q) : (code k).length ≤ width q := by
  rcases k with _|⟨(_|_|_),j,back⟩|j|j|j <;>
    simp [code,phase,unary,width] <;> omega

end Access
end Series
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
