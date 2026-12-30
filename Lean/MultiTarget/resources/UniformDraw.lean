import UniformPorts
import OracleCost

/-! Fair bits for the actual draws of the Figure 5 CPA test. Fallbacks
and both message lists are sampled before the left-or-right replies.
Salts and two pads per slot are sampled afterwards. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation PrivateCoins Rewind Figure5MixtureSecurity SHAKEMatrix
open Frodo.KEM (Profile)
open private SHAKEMatrix.flat_pair from SecurityProofs.Shared.SHAKEMatrix
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 7500
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c : ℕ}
local notation "J" => GHS5.Slot u c
local notation "M" => Field p
local notation "Pads" => ((J → M) × (J → M))

def index (l : ℕ) : Bits l ≃ Fin (2^l) :=
  (Equiv.piCongrRight (fun _ => finTwoEquiv.symm)).trans finFunctionFinEquiv

theorem index_uniform (l : ℕ) :
    (flat (Bits l)).map (index l) = flat (Fin (2^l)) :=
  flat_equiv _

def byteDraw (n : ℕ) : Bits (n*8) ≃ Ietf.Bytes n :=
  ((finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
    ((Equiv.piCongrRight fun _ => index 8).trans (SeededEncryption.bytesEquiv n))

def repeated {A : Type} {k : ℕ} (e : Bits k ≃ A) (n : ℕ) :
    Bits (n*k) ≃ (Fin n → A) :=
  ((finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight fun _ => e)

def slots {A : Type} {k : ℕ} (e : Bits k ≃ A) (u c : ℕ) :
    Bits (u*c*k) ≃ (GHS5.Slot u c → A) :=
  (repeated e (u*c)).trans (finProdFinEquiv.symm.arrowCongr (Equiv.refl _))

def together {A B : Type} {a b : ℕ} (e : Bits a ≃ A) (f : Bits b ≃ B) :
    Bits (a+b) ≃ (A × B) :=
  concat.symm.trans (Equiv.prodCongr e f)

def chooseBits (p : Profile) (u c : ℕ) :=
  u*(p.secBytes*8) + (u*c*(p.secBytes*8) + u*c*(p.secBytes*8))

def guessBits (p : Profile) (u c : ℕ) :=
  u*c*(p.saltBytes*8) + (u*c*(p.secBytes*8) + u*c*(p.secBytes*8))

def drawBits (p : Profile) (u c : ℕ) := chooseBits p u c + guessBits p u c

theorem drawBits_eq (p : Profile) (u c : ℕ) :
    drawBits p u c = (u+4*(u*c))*(p.secBytes*8) + u*c*(p.saltBytes*8) := by
  unfold drawBits chooseBits guessBits
  ring

theorem drawBits_poly (p : Profile) {u c : ℕ → ℕ} (hu : Poly u) (hc : Poly c) :
    Poly (fun n => drawBits p (u n) (c n)) := by
  simp_rw [drawBits_eq]
  exact ((hu.add ((Poly.const 4).mul (hu.mul hc))).mul (Poly.const _)).add
    ((hu.mul hc).mul (Poly.const _))

def chooseDraw (p : Profile) (u c : ℕ) :
    Bits (chooseBits p u c) ≃ (Fin u → Field p) × (GHS5.Slot u c → Field p) ×
      (GHS5.Slot u c → Field p) :=
  let f := byteDraw p.secBytes
  together (repeated f u) (together (slots f u c) (slots f u c))

def guessDraw (p : Profile) (u c : ℕ) :
    Bits (guessBits p u c) ≃ (GHS5.Slot u c → Salt p) × (GHS5.Slot u c → Field p) ×
      (GHS5.Slot u c → Field p) :=
  let f := slots (byteDraw p.secBytes) u c
  together (slots (byteDraw p.saltBytes) u c) (together f f)

def drawTest (g : Wire.Guess p u c) (mode : Public.Mode) :
    Public.Adversary J (Wire.Plain p) M (Body p) ((J → Wire.Plain p) × (Fin u → M) × (J → M)) where
  choose pk := ((flat _).map (chooseDraw p u c)).bind fun v =>
    PMF.pure (v.2.1,v.2.2,pk,v.1,v.2.2)
  guess st ct := ((flat _).map (guessDraw p u c)).bind fun v =>
    g st.1 st.2.1 st.2.2 ct v.1 v.2 mode

open private Wire.uniformList from CoinGame

private theorem list_flat (X Y : Type) [Fintype X] [Fintype Y] [Nonempty Y]
    [h : Fintype (X → Y)] : Wire.uniformList X Y = @flat (X → Y) h _ := by
  unfold Wire.uniformList
  congr 1
  exact Subsingleton.elim _ _

theorem drawTest_eq (g : Wire.Guess p u c) (mode : Public.Mode) :
    drawTest g mode = Wire.sampleTest g mode := by
  unfold drawTest Wire.sampleTest
  congr 1
  · funext pk
    rw [flat_equiv,← SHAKEMatrix.flat_pair (Fin u → M) _,← SHAKEMatrix.flat_pair (J → M) (J → M)]
    simp only [PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]
    rw [list_flat J M]
  · funext st ct
    rw [flat_equiv,← SHAKEMatrix.flat_pair (J → Salt p) Pads]
    simp only [PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]
    rw [list_flat J (Salt p)]

theorem trial_uniform {I : Type} [Fintype I] (B : Shared.Monitor p I) (T : Table p)
    (l : ℕ) (pos : 0 < 2^l) :
    ((flat (Bits l)).bind fun r => B.trial T (index l r).val) =
      B.output T (.amplified (2^l) pos) := by
  rw [Shared.Monitor.output]
  rw [←index_uniform l]
  simp only [PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]


variable {I : Type} [Fintype I]

def binaryOutput (B : Shared.Monitor p I) (T : Table p) (l : ℕ) :=
  (flat (Bits l)).bind fun r => B.trial T (index l r).val

theorem binaryOutput_eq (B : Shared.Monitor p I) (T : Table p) (l : ℕ) (mode : Public.Mode)
    (window : Meter.draws mode = 2^l) : binaryOutput B T l = B.output T mode := by
  cases mode with
  | once =>
    change 1 = 2^l at window
    have zero (r : Bits l) : (index l r).val = 0 := by
      have h := (index l r).isLt
      omega
    simp [binaryOutput,zero,Shared.Monitor.output]
  | amplified L pos =>
    change L = 2^l at window
    subst L
    exact trial_uniform B T l pos

variable [NeZero u] [NeZero c] (build : Wire.PublicData p u c → Wire.OracleMonitor p I)

def binaryGuess (q l : ℕ) : Wire.Guess p u c := fun pk fb m ct s w mode =>
  let B := build ⟨fun i => (pk (i,0)).1,fb,s,w,ct,m⟩
  ((flat _).map (Wire.coefficients p (Program.total mode q))).bind fun seed =>
    binaryOutput (B.atTape (eval seed)) (pk (0,0)).2 l

theorem binaryTest_eq (q l : ℕ) (mode : Public.Mode) (window : Meter.draws mode = 2^l) :
    drawTest (binaryGuess build q l) mode = Wire.sampleTest (Wire.shortGuess build q) mode := by
  rw [drawTest_eq]
  simp only [Wire.sampleTest,binaryGuess,Wire.shortGuess,Wire.uniform_coefficients,
    binaryOutput_eq _ _ _ _ window]

end
end Frodo.Security.SeedOnly.UniformGate
