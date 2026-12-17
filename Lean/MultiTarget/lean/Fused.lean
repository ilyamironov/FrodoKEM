import PortWatch
import Transport

/-! A public lane can be charged once. The derivation response preserves
the final address, so both labels may be tested before either response. -/
namespace Frodo.Security.SeedOnly.Transport
open GHS5 QuantumDecapInstrument QuantumDecapInstrument.Sequence QuantumPuncture
open Rewind Rewind.ReplyLayer
open Figure5MeasuredCompiler (compressedRead_sum)
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]
local notation "J" => Slot u c
local notation "I" => Z × QuantumChallengeCell.DB (D × M × S) R
local notation "H" => (Slot u c → M) × (Slot u c → R) × Bool
attribute [local instance 2000] Classical.typeDecidableEq

variable (V : View u c D M S R C) (l : List (Slot u c))
  (p : Port (D × M × S) (R × M) Z) (f : Port (C × S × M) M Z)

def fused : Probe I J M :=
  TwoMarks.probe (dg V) V.body V.salt V.pad
    (fun zd => ⟨some (p.address zd.1),some (f.address zd.1)⟩)
    (LinearIsometryEquiv.refl ℂ _)
    ((Frame.gRead (seedPort V.tables.pre p)).trans (Ports.work (fixedQuery f V.tables.final)))

private theorem stable_inv (stable : ∀ y z, f.address (p.write y z) = f.address z)
    (a : Option R) (z : Z) :
    f.address ((QuantumDecapInstrument.Sequence.update (seedPort V.tables.pre p) a).symm z) = f.address z := by
  cases a with
  | none => rfl
  | some r =>
    let y := (r, V.tables.pre (p.address z))
    change f.address ((p.write y).symm z) = _
    simpa using (stable y ((p.write y).symm z)).symm

private theorem keep_if_zero {A : Type} [Fintype A] (E : Finset A) (ψ : State A)
    (zero : ∀ a ∈ E, ψ a = 0) : keep E ψ = ψ := by
  ext a
  by_cases h : a ∈ E
  · simp [keep,h,zero _ h]
  · simp [keep,h]

theorem fused_same (stable : ∀ y z, f.address (p.write y z) = f.address z) (h : H) (ψ : State I) :
    let w := keep ((fused V p f).layer h.1).marked ψ
    (fused V p f).reference w =
      ((changed V l p h).trans (Ports.work (fixedQuery f (last V h)))) w := by
  intro w
  have mem (z : Z) (d : QuantumChallengeCell.DB (D × M × S) R) :
      (z,d) ∈ ((fused V p f).layer h.1).marked ↔
        (∃ j, p.address z = xs (dg V) V.salt h.1 j) ∨
        (∃ j, f.address z = ys V.body V.salt (keys V.pad h.1) j) := by
    rw [fused, TwoMarks.marked_iff]
    simp only [Option.some.injEq,xs,ys,keys]
  have gone (z : Z) (d : QuantumChallengeCell.DB (D × M × S) R)
      (hit : (∃ j, p.address z = xs (dg V) V.salt h.1 j) ∨
        (∃ j, f.address z = ys V.body V.salt (keys V.pad h.1) j)) : w (z,d) = 0 := by
    simp [w,keep,(mem z d).mpr hit]
  have okG : keep ((Ports.pairProbe (dg V) V.body V.salt V.pad V.tables.pre p).layer h.1).marked w = w := by
    apply keep_if_zero
    rintro ⟨z,d⟩ hm
    rw [Ports.pairProbe,TwoMarks.marked_iff] at hm
    rcases hm with ⟨j,hj⟩|⟨j,hj⟩
    · exact gone z d (.inl ⟨j,Option.some.inj hj⟩)
    · contradiction
  let w' := Frame.gRead (seedPort V.tables.pre p) w
  have okF : keep ((Ports.finalProbe (R:=R) (dg V) V.body V.salt V.pad V.tables.final f).layer h.1).marked w' = w' := by
    apply keep_if_zero
    rintro ⟨z,d⟩ hm
    rw [Ports.finalProbe,TwoMarks.marked_iff] at hm
    rcases hm with ⟨j,hj⟩|⟨j,hj⟩
    · contradiction
    have off (a : Option R) (db : QuantumChallengeCell.DB (D × M × S) R) :
        w (((QuantumDecapInstrument.Sequence.update (seedPort V.tables.pre p) a).symm z),db) = 0 :=
      gone _ _ (.inr ⟨j,(stable_inv V p f stable a z).trans (Option.some.inj hj)⟩)
    unfold w'
    rw [Frame.gRead_apply,compressedRead_sum]
    simp only [off,mul_zero,Finset.sum_const_zero]
  have g := Ports.pair_same (dg V) V.body V.salt V.pad V.tables.pre p h.1 h.2.1 l w
  have e := Ports.final_same (dg V) V.body V.salt V.pad V.tables.final f h.1 V.ret h.2.2 w'
  dsimp only at g e
  rw [okG] at g
  rw [okF] at e
  change w' = changed V l p h w at g
  change Ports.work (fixedQuery f V.tables.final) w' = Ports.work (fixedQuery f (last V h)) w' at e
  change Ports.work (fixedQuery f V.tables.final) w' = Ports.work (fixedQuery f (last V h)) (changed V l p h w)
  rw [e,g]
end
end Frodo.Security.SeedOnly.Transport
