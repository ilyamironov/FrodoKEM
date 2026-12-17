import Ports
import ReplyLayer

/-! Instantiate the public probes with the actual address wires of the
two FrodoKEM ports. A paired port tests only its derivation address.
A final port tests the whole ciphertext and the padded prekey. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Ports
open QuantumChallengeCell QuantumDecapInstrument.Sequence SeedOnly
open TwoMarks ReplyLayer
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D S C M J R Z : Type} [Fintype D] [Fintype M] [Fintype S]
  [Fintype J] [Fintype Z] [Fintype R] [Nonempty R] [LinearOrder (D × M × S)]
attribute [local instance 2000] Classical.typeDecidableEq

private theorem mem_marks {I Y A : Type} (a : I → Y) (p : Port Y A Z) (z : Z) (d : DB D R) :
    (z,d) ∈ marks a p ↔ ∃ i, p.address z = a i := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

variable (dg : J → D) (body : J → C) (s : J → S) (pad : J → Equiv.Perm M)

section Pair
variable (g : D × M × S → M) (p : Port (D × M × S) (R × M) Z)

def pairProbe : Probe (Z × DB (D × M × S) R) J M :=
  probe dg body s pad (fun zd => ⟨some (p.address zd.1), none⟩)
    (LinearIsometryEquiv.refl ℂ _) (Frame.gRead (seedPort g p))

theorem pair_marks (m : J → M) :
    ((pairProbe dg body s pad g p).layer m).marked = marks (X:=D × M × S) (R:=R) (xs dg s m) p := by
  ext ⟨z,d⟩
  rw [pairProbe,marked_iff]
  simp [mem_marks,xs]

theorem pair_same (m : J → M) (r : J → R) (issued : List J) (v : State (Z × DB (D × M × S) R)) :
    let q := pairProbe dg body s pad g p
    let w := keep (q.layer m).marked v
    q.reference w = Frame.undo (xs dg s m) r (fun _ => issued)
      (Frame.gRead (seedPort (Patch.patch (xs dg s m) g (keys pad m)) p)
        ((Frame.undo (xs dg s m) r (fun _ => issued)).symm w)) := by
  dsimp only
  rw [pair_marks]
  exact pair_agree (xs dg s m) r issued p g (keys pad m) v
end Pair

section Final
variable (f : C × S × M → M) (p : Port (C × S × M) M Z)

def finalProbe : Probe (Z × DB (D × M × S) R) J M :=
  probe dg body s pad (fun zd => ⟨none, some (p.address zd.1)⟩)
    (LinearIsometryEquiv.refl ℂ _) (work (fixedQuery p f))

theorem final_marks (m : J → M) :
    ((finalProbe (R:=R) dg body s pad f p).layer m).marked =
      marks (X:=D × M × S) (R:=R) (ys body s (keys pad m)) p := by
  ext ⟨z,d⟩
  rw [finalProbe,marked_iff]
  simp [mem_marks,ys,keys]

theorem final_same (m vkeys : J → M) (b : Bool) (v : State (Z × DB (D × M × S) R)) :
    let q := finalProbe (R:=R) dg body s pad f p
    let w := keep (q.layer m).marked v
    q.reference w = work (fixedQuery p (if b then Patch.patch (ys body s (keys pad m)) f vkeys else f)) w := by
  dsimp only
  rw [final_marks]
  exact final_agree (ys body s (keys pad m)) p f vkeys b v
end Final

section Reply
variable (g : D × M × S → M) (f : C × S × M → M)
    (d : D) (ct : C) (salt : S) (z : M) (a : Option (D × M × S))

def replyLabels : Labels D M S C :=
  ⟨a.map (fun x => (d,x.2.1,salt)), some (ct,salt,(a.map fun x => g (d,x.2.1,salt)).getD z)⟩

def replyCandidates := candidates dg body s pad (replyLabels g d ct salt z a)

theorem reply_bound :
    (replyCandidates dg body s pad g d ct salt z a).card ≤ 2 * occupancy (fun _ : J => ()) s :=
  two_bound _ _ _ _ _

theorem reply_same (m vkeys : J → M) (b : Bool) :
    ¬(∃ l ∈ replyCandidates dg body s pad g d ct salt z a, m l.1 = l.2) →
      (if b then Patch.patch (ys body s (keys pad m)) f vkeys else f)
        (ct,salt,(a.map fun x => Patch.patch (xs dg s m) g (keys pad m) (d,x.2.1,salt)).getD z) =
        f (ct,salt,(a.map fun x => g (d,x.2.1,salt)).getD z) := by
  intro no
  let U := LinearIsometryEquiv.refl ℂ (State Unit)
  let labels := fun _ : Unit => replyLabels g d ct salt z a
  have misses := not_or.mp (mt (marked_iff dg body s pad labels U U m ()).mpr
    (fun hit => no (Finset.mem_filter.mp hit).2))
  have same :
      (a.map fun x => Patch.patch (xs dg s m) g (keys pad m) (d,x.2.1,salt)).getD z =
        (a.map fun x => g (d,x.2.1,salt)).getD z := by
    cases a with
    | none => rfl
    | some x =>
      exact Patch.outside _ _ _ _ (fun j e => misses.1 ⟨j,congrArg some e.symm⟩)
  rw [same]
  cases b with
  | false => simp
  | true =>
    simp only [ite_true]
    exact Patch.outside _ _ _ _ (fun j e => misses.2 ⟨j,congrArg some e.symm⟩)
end Reply

end
end Frodo.Security.QuantumPuncture.Rewind.Ports
