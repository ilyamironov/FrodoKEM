import Selector.ForkRead
import Selector.ForkIndex
import SecurityProofs.Quantum.GHS5.Screen
import SecurityProofs.Quantum.GHS5.Mask
import SecurityProofs.Quantum.GHS5.Rate

/-! Public query sampling and its expected decryption failure. -/
namespace Frodo.Security.GHS5
open QuantumDecapInstrument QuantumExtract QuantumPuncture QuantumDecapInstrument.Sequence
open Figure5MixtureSecurity SHAKEMatrix
open GHS25.Selector
open scoped Classical

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4000
set_option maxRecDepth 5500

variable {PK SK M R C S K Z : Type} {u c : ℕ}
  [Fintype R] [Nonempty R] [Fintype M] [Nonempty M] [Fintype PK]
  [Fintype S] [Fintype Z] [LinearOrder (PK × M × S)]
  [Fintype SK] [Fintype C] [Fintype K] [Nonempty S] [Nonempty K]

namespace Plan

/-- Uniform query measurement is deferred to the trace. Challenge draws
return only the ordinary value with the game's default for a blank. The
extraction rule reads the public fibers and masks all issued addresses. -/
def selectorTrace (enc : PK → M → R → C) (pk : Fin u → PK)
    (z : R) (salt : Slot u c → S) (w : Tape u c PK M C S K) (b : Bool) :
    Plan u c PK M R C S K Z → History u C S → Finset (PK × M × S) →
    Ket (PK × M × S) R Z → Search.Trace (PK × M × S)
  | .done _, _, _, _ => .done
  | .gate U t, l, F, v => selectorTrace enc pk z salt w b t l F (compute U v)
  | .readG P t, l, F, v => .read (fun x => ‖Tree.addressPart P v x‖)
      (selectorTrace enc pk z salt w b t l F (Tree.addressQuery P v))
  | .readH P t, l, F, v =>
      selectorTrace enc pk z salt w b t l F (compute (fixedQuery P w.1) v)
  | .observe p t, l, F, v => Search.branch fun o =>
      selectorTrace enc pk z salt w b (t o) l F (Measured.visible p v o)
  | .challenge j t, l, F, v =>
    let p := pk j.1
    let m := w.2.1 j
    let s := salt j
    Search.branch fun r =>
      let ct := enc p m r
      let k := if b then w.1 (p,m,ct,s) else w.2.2 j
      selectorTrace enc pk z salt w b (t (ct,s,k)) ((j.1,ct,s)::l)
        (insert (p,m,s) F) (cut (p,m,s) (fun o => o.getD z) v r)
  | .decap i ct s t, l, F, v =>
    if forbidden true pk l i ct s then .done else
      Search.branch fun a =>
        selectorTrace enc pk z salt w b (t (outcome w.1 (pk i) ct s a)) l F
          (extPart (mask F (fibers enc (pk i) ct s)) v a)

end Plan

def publicOwner (pk : Fin u → PK) (x : PK × M × S) : Option (Fin u) :=
  if h : ∃ i, pk i = x.1 then some h.choose else none

def output (enc : PK → M → R → C) (pk : Fin u → PK) (z : R)
    (A : Adversary u c PK M R C S K Z) (g : ℕ)
    (w : Tape u c PK M C S K) (salt : Slot u c → S) (b : Bool) : Fin u → ℝ :=
  Search.userMass ((A.screen.plan pk).selectorTrace enc pk z salt w b [] ∅
    (uniformTable (A.screen.initial pk))) g (publicOwner pk)

def selectedTrial (P : STU.Base PK SK C M R) (ks : Keys u PK SK) (z : R)
    (A : Adversary u c PK M R C S K Z) (g : ℕ)
    (w : Tape u c PK M C S K) (salt : Slot u c → S) (b : Bool) : ℝ :=
  ∑ i, output P.enc (pub ks) z A g w salt b i * singleWorst P (ks i)

theorem selectedTrial_nonneg (P : STU.Base PK SK C M R) (ks : Keys u PK SK) (z : R)
    (A : Adversary u c PK M R C S K Z) (g : ℕ)
    (w : Tape u c PK M C S K) (salt : Slot u c → S) (b : Bool) :
    0 ≤ selectedTrial P ks z A g w salt b :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Search.userMass_nonneg _ _ _ _) ENNReal.toReal_nonneg

/-- This averaged score includes all tapes and the hidden bit. -/
def selectedRate (P : STU.Base PK SK C M R) (z : R)
    (A : Adversary u c PK M R C S K Z) (g : ℕ) (ks : Keys u PK SK) : ℝ :=
  mean (flat (Tape u c PK M C S K)) fun w => mean (flat (Slot u c → S)) fun salt =>
    mean (flat Bool) (selectedTrial P ks z A g w salt)

theorem selection_mean_nn {I : Type} [Fintype I] (μ : PMF I) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ mean μ f :=
  Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (h i)

theorem selectedRate_nonneg (P : STU.Base PK SK C M R) (z : R)
    (A : Adversary u c PK M R C S K Z) (g : ℕ) (ks : Keys u PK SK) :
    0 ≤ selectedRate P z A g ks :=
  selection_mean_nn _ fun w => selection_mean_nn _ fun salt => selection_mean_nn _ (selectedTrial_nonneg P ks z A g w salt)

end
end Frodo.Security.GHS5
