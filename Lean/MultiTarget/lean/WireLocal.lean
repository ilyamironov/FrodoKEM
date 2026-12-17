import Adaptive
import Paired
import WireFinish
import WireMean
import WireProb

/-! Instantiate the compiled tester using the slot public keys, tagged
expansion and the reduction's own digest and fallback coins. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity SHAKEMatrix Figure5Expansion
open Frodo.KEM (Profile)
open Games Rewind
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 150000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4400
set_option pp.maxSteps 320
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u n : ℕ} {W : Type} [Fintype W] [NeZero u]
    [LinearOrder (Derive p)]
variable (base : Ietf.Primitives) (A : Parallel.Strategy p W n u)
    (c D Q d : ℕ) [NeZero c] (fit : ∀ pk, Parallel.Fits (A.play pk) D Q d)
local notation "J" => GHS5.Slot u c
local notation "Work" => Parallel.Work p W n
local notation "Msg" => Field p
local notation "Rand" => Seed p
local notation "Coins" => Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p)


def tester (v : J → Rich p) : Signed.Test J Msg (Salt p) Coins (Body p) :=
  let pubs : Fin u → Pub p := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let fb := fun i => (v (i,0)).2.2.2
  let dig := g ∘ pubs
  let enc := fun x => (pke p (primitives p base T)).encrypt (pubs (Function.invFun dig x))
  let t := A.play pubs
  let start : History p u c := Hist.empty
  let witness := cfg (u:=u) base c (Classical.arbitrary _,T,g)
  Transport.readout dig fb enc TwoMarks.pad (emit g (Parallel.compile t) start)
    (A.initial pubs) (A.unit pubs) (parallel_paired g t start)
    (parallel_bound witness t D Q d (fit pubs))

def overhead (p : Profile) (u c Q : ℕ) :=
  seedCost u c (Field p) (Salt p) (Seed p) Q + Transport.collision u c (Field p) (Salt p)

def fixedDelta (θ : Setup p u) :=
  Signed.delta (Public.ciphertexts (richEnc p base) (view base c θ))
    (tester base A c D Q d fit (view base c θ))

private theorem align {B Idx M S R C : Type} [Fintype Idx] [Fintype M] [Nonempty M] [Fintype R]
    [Nonempty R] [Fintype S] [Nonempty S] [Nonempty B] (e f : Fintype B)
    (ct : (Idx → M) → (Idx → R) → Idx → C) (t : Signed.Test Idx M S B C) :
    (letI : Fintype B := e; Signed.delta ct t) = (letI : Fintype B := f; Signed.delta ct t) := by
  rw [Subsingleton.elim e f]

private def coinEnum (p : Profile) (u c : ℕ) :
    Fintype (Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p)) :=
  letI : ∀ A : Type, DecidableEq A := Classical.typeDecidableEq
  inferInstance

theorem local_nonneg (θ : Setup p u) (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    0 ≤ Transport.price u c Msg (Salt p) (Q+d) L hL (fixedDelta base A c D Q d fit θ) := by
  let a := cfg base c θ
  let pr := primitives p base θ.2.1
  let start : History p u c := Hist.empty
  let t := A.play a.pubs
  unfold fixedDelta
  rw [align _ (coinEnum p u c)]
  exact Transport.price_nonneg (digest a) (fun i => (a.keys i).2.2)
    (registered pr a).enc TwoMarks.pad (emit a.g (Parallel.compile t) start)
    (A.initial a.pubs) (A.unit a.pubs) (parallel_paired a.g t start)
    (parallel_bound a t D Q d (fit a.pubs))
    (Public.ciphertexts (richEnc p base) (view base c θ)) L hL size

private theorem combine (r s : Bool → ℝ) (x y z : ℝ)
    (hop : ∀ b, |r b-s b| ≤ x) (main : |s true-s false| ≤ 2*y+z) :
    |r true - r false| ≤ 2*(x+y) + z := by
  have a := abs_sub_le (r true) (s true) (r false)
  have b := abs_sub_le (s true) (s false) (r false)
  rw [abs_sub_comm (s false)] at b
  linarith only [a,b,main,hop true,hop false]

theorem local_rates (θ : Setup p u)
    (inj : Function.Injective (digest (cfg base c θ)))
    (ε : ℝ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spr : ∀ i, GHS5.Spread (registered (primitives p base θ.2.1) (cfg base c θ))
       (digest (cfg base c θ) i) ε)
    (large : 4 ≤ Fintype.card (Seed p))
    (L : ℕ) (hL : 1 ≤ L) (size : 2*(Q+d) ≤ L^2) :
    |actual base A c θ true - actual base A c θ false| ≤
      2*(priceMean (primitives p base θ.2.1) (cfg base c θ) Q d ε + overhead p u c Q) +
        Transport.price u c Msg (Salt p) (Q+d) L hL (fixedDelta base A c D Q d fit θ) := by
  let a := cfg base c θ
  let pr := primitives p base θ.2.1
  let start : History p u c := Hist.empty
  let t := A.play a.pubs
  let z : Rand := Classical.arbitrary _
  apply combine (actual base A c θ) (fun b => simMean pr a b z t (A.initial a.pubs))
  · intro b
    exact figure5_mean pr a inj b z t (A.initial a.pubs) (A.unit a.pubs) D Q d (fit a.pubs) ε lo hi spr
  · have he : Public.ciphertexts (richEnc p base) (view base c θ) =
        Exchange.bodyAt (c:=c) (digest a) (registered pr a).enc := by
      funext m r j
      exact (congrFun (congrFun (registered_enc pr a inj j.1) (m j)) (r j)).symm
    unfold fixedDelta
    rw [he,align _ (coinEnum p u c)]
    exact Transport.simulator_rates (digest a) (fun i => (a.keys i).2.2)
      (registered pr a).enc TwoMarks.pad (emit a.g (Parallel.compile t) start)
      (A.initial a.pubs) (A.unit a.pubs) (parallel_paired a.g t start)
      (parallel_bound a t D Q d (fit a.pubs)) inj TwoMarks.pad_sum z large L hL size
end
end Frodo.Security.SeedOnly.Wire
