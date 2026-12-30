import DispatchBank

/-! Width and polynomial preservation for encoded measurement histories. -/
namespace Frodo.Security.SeedOnly.PrivateCoins.Dispatch
open Frodo Figure5Expansion QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell Control Simulation
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5500

private def flatten (A : Type) : (n : ℕ) → Space Unit A n → (Fin n → A)
  | 0,_ => Fin.elim0
  | n+1,z => Fin.cases z.1 (flatten A n z.2)

private theorem flatten_inj (A : Type) (n : ℕ) : Function.Injective (flatten A n) := by
  induction n with
  | zero => exact fun a b _ => Subsingleton.elim (α:=Unit) a b
  | succ n ih =>
    intro a b h
    apply Prod.ext
    · simpa [flatten] using congrFun h 0
    · apply ih
      funext i
      simpa [flatten] using congrFun h i.succ

/-- Store the records consecutively. Each wire has a fixed address. -/
def history {A : Type} {w : ℕ} (code : A ↪ (Fin w → Bool)) (n : ℕ) :
    Space Unit A n ↪ (Fin (n*w) → Bool) where
  toFun z i := code (flatten A n z (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  inj' := by
    intro a b h
    apply flatten_inj
    funext i
    apply code.injective
    funext j
    simpa using congrFun h (finProdFinEquiv (i,j))

variable {P : ℕ → Profile} {Y I : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Fintype (I n)]
    {w x y : ℕ → ℕ}

theorem polynomial
    (d : ∀ n, Dispatch (P n) (Y n) (I n) (w n))
    (code : ∀ n, Y n ↪ (Fin (w n) → Bool)) (h : ∀ n, Tape (P n))
    (hw : Poly w) (hi : Poly (fun n => Storage.bits (I n)))
    (ha : Poly (fun n => (d n).calls)) (hb : Poly (fun n => (d n).queries (h n)))
    (hc : Poly (fun n => (d n).locals (h n))) (hx : Poly x) (hy : Poly y) :
    Poly (fun n => ((d n).compile (code n)).calls) ∧
    Poly (fun n => (((d n).compile (code n)).lower (h n)).charge (x n) (y n)) ∧
    Poly (fun n => Storage.bits (Y n × I n)) := by
  simp only [compile_calls,compile_charge]
  exact ⟨ha,(hb.mul hx).add (hc.mul hy),(hw.add hi).of_le fun n => width _ (code n)⟩

theorem copy_polynomial
    (code : ∀ n, Y n ↪ (Fin (w n) → Bool)) (h : ∀ n, Tape (P n))
    (hw : Poly w) (hi : Poly (fun n => Storage.bits (I n))) (hy : Poly y) :
    Poly (fun n => ((((copyBits (R:=I n)).compile (code n)).lower (h n)).charge (x n) (y n))) ∧
    Poly (fun n => Storage.bits (Y n × Bank (w n) (I n))) := by
  constructor
  · apply ((hw.add (Poly.const 1)).mul hy).of_le
    intro n
    obtain ⟨_,hq,hl⟩ := copy_cost (R:=I n) (code n) (h n)
    rw [Shared.Circuit.price,Shared.classicalWork,hq,hl,zero_mul,zero_add]
  · apply (hw.add (hw.add hi)).of_le
    intro n
    exact (width _ (code n)).trans (Nat.add_le_add_left
      (width (I n) (Function.Embedding.refl (Fin (w n) → Bool))) _)

end
end Frodo.Security.SeedOnly.PrivateCoins.Dispatch
