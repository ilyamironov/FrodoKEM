import Realize
import ControlBranch
import ExchangeSigned
import SignedGlobal

/-! A public readout circuit for each key vector. The ciphertext vector,
salts and private random coins specify its reference gates. The alternate
gates carry the two challenge worlds for the comparison proof. -/
namespace Frodo.Security.SeedOnly.Transport
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence QuantumPuncture
open Rewind Rewind.ReplyLayer
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
set_option pp.maxSteps 350

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "J" => Slot u c
local notation "X" => D × M × S
local notation "I" => Z × QuantumChallengeCell.DB (D × M × S) R
local notation "A" => Code u c D M S R C M Z
local notation "H" => (Slot u c → M) × (Slot u c → R) × Bool
local notation "Y" => Z ⊕ Option (D × M × S)
local notation "B" => Branch.Tree I J M Y H Prod.fst

local notation "Coins" => Exchange.Coins (Slot u c) D M S C
attribute [local instance 2000] Classical.typeDecidableEq
set_option warn.classDefReducibility false
variable [Fintype C] [Nonempty S]
variable (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)


def context (s : J → S) (w : Coins) (ct : J → C) : View u c D M S R C :=
  ⟨pk,enc,s,ct,⟨w.1,w.2.1,fb⟩,fun j => pad (w.2.2.1 j),w.2.2.2⟩

def controller (s : J → S) (w : Coins) (ct : J → C) :
    Control.Compiled (Control.Space (M × I) (Y ⊕ M) (height a)) J M H Prod.fst
      (q+d) (2 * occupancy (fun _ : J => ()) s) :=
  let V := context pk fb enc pad s w ct
  Branch.compile (realize V a []) (fits V paired [] cap le_rfl)
    (QuantumChallengeCell.emptyInit ψ) (empty_unit ψ unit)

theorem run_eq (inj : Function.Injective pk)
    (m : J → M) (s : J → S) (r : J → R) (g : Exchange.G D M S) (f : Exchange.F C S M)
    (t v : J → M) (b : Bool) :
    (controller pk fb enc pad a ψ unit paired cap s (g,f,t,v) (Exchange.bodyAt pk enc m r)).score (m,r,b) =
      swapped ⟨Patch.patch (Exchange.addr (fun j : J => pk j.1) s m) g (Exchange.keys m pad t),
        if b then Patch.patch (Exchange.final (Exchange.bodyAt pk enc m r) s (Exchange.keys m pad t)) f v
        else f,fb⟩ pk s m r v enc a [] (QuantumChallengeCell.emptyInit ψ) := by
  let V := context pk fb enc pad s (g,f,t,v) (Exchange.bodyAt pk enc m r)
  let x : State I := QuantumChallengeCell.emptyInit ψ
  have e : undo V [] (m,r,b) x = x := Frame.undo_empty (xs (dg V) V.salt m) r x
  have h := score V inj (m,r,b) (fun _ => rfl) paired [] x
  rw [e] at h
  exact (Branch.compile_score (realize V a []) (fits V paired [] cap le_rfl) x (empty_unit ψ unit) (m,r,b)).trans h

def readout : Signed.Test J M S Coins C :=
  Signed.testOf (controller pk fb enc pad a ψ unit paired cap)

def collision (u c : ℕ) (M S : Type) [Fintype M] [Fintype S] :=
  ((Fintype.card (Slot u c)).choose 2 : ℝ) / (Fintype.card M * (Fintype.card S:ℝ))

def price (u c : ℕ) (M S : Type) [Fintype M] [Fintype S] (q L : ℕ)
    (hL : 1 ≤ L) (P : Public.Mode → ℝ) :=
  min (2*q*P .once + 32*(q:ℝ)^2*Public.tau (Slot u c) S / Fintype.card M)
      (4*P (.amplified L hL) + 64*((4*(L:ℝ)^2-1)/3)*q*Public.tau (Slot u c) S / Fintype.card M)

theorem physical_rates (inj : Function.Injective pk)
    (pads : ∀ (m : J → M) (f : (J → M) → ℝ),
      (∑ t : J → M, f (fun j => pad (t j) (m j))) = ∑ k, f k)
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(q+d) ≤ L^2) :
    |Exchange.physical pk fb enc a ψ true - Exchange.physical pk fb enc a ψ false| ≤
      2*collision u c M S + price u c M S (q+d) L hL
        (Signed.delta (Exchange.bodyAt pk enc) (readout pk fb enc pad a ψ unit paired cap)) := by
  let P := controller pk fb enc pad a ψ unit paired cap
  exact (Exchange.compare_compiled pk fb enc a ψ P unit pad pads
    (run_eq pk fb enc pad a ψ unit paired cap inj)).trans (add_le_add le_rfl
      (Signed.delta_rates P (Exchange.side true) (Exchange.side false) (Exchange.bodyAt pk enc)
        (fun _ _ => rfl) (fun _ _ => rfl) L hL size))

theorem price_nonneg (ct : (J → M) → (J → R) → J → C)
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(q+d) ≤ L^2) :
    0 ≤ price u c M S (q+d) L hL
      (Signed.delta ct (readout pk fb enc pad a ψ unit paired cap)) :=
  Signed.rates_nonneg (controller pk fb enc pad a ψ unit paired cap) (Exchange.side true)
    ct (fun _ _ => rfl) L hL size

end
end Frodo.Security.SeedOnly.Transport
