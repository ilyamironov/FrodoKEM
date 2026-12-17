import Branch
import Ports
import SeedSwap
import ReplyLayer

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
attribute [local instance 2000] Classical.typeDecidableEq

structure View (u c : ℕ) (D M S R C : Type) where
  pk : Fin u → D
  enc : D → M → R → C
  salt : Slot u c → S
  body : Slot u c → C
  tables : Tables u D M S C M
  pad : Slot u c → Equiv.Perm M
  ret : Slot u c → M

variable (V : View u c D M S R C)

def dg (j : J) := V.pk j.1

def pre (h : H) := Patch.patch (xs (dg V) V.salt h.1) V.tables.pre (keys V.pad h.1)

def last (h : H) := if h.2.2 then
    Patch.patch (ys V.body V.salt (keys V.pad h.1)) V.tables.final V.ret else V.tables.final

def patched (h : H) : Tables u D M S C M := ⟨pre V h, last V h, V.tables.fallback⟩

def issued (l : List J) : History u C S := l.map fun j => (j.1,V.body j,V.salt j)

def undo (l : List J) (h : H) : Unitary I :=
  Frame.undo (xs (dg V) V.salt h.1) h.2.1 (fun _ => l)

def changed (l : List J) (p : Port X (R × M) Z) (h : H) : Unitary I :=
  ((undo V l h).symm.trans (Frame.gRead (seedPort (pre V h) p))).trans (undo V l h)

def select (i : Fin u) (ct : C) (s : S) (w : I) : Option X :=
  QuantumExtract.extraction (fibers V.enc (V.pk i) ct s) w.2

def Consistent (h : H) : Prop :=
  ∀ j : J, V.body j = V.enc (V.pk j.1) (h.1 j) (h.2.1 j)

theorem extract_same (inj : Function.Injective V.pk) (h : H) (ok : Consistent V h)
    (l : List J) (i : Fin u) (ct : C) (s : S)
    (legal : ¬Plan.forbidden false V.pk (issued V l) i ct s) (w : I) :
    select V i ct s (w.1,Frame.swaps (xs (dg V) V.salt h.1) h.2.1 l w.2) =
      select V i ct s w := by
  apply Frame.extraction_swaps V.enc (xs (dg V) V.salt h.1) h.2.1 l (ct,V.pk i,s) _ w.2
  intro hm
  obtain ⟨j,hj,e⟩ := List.mem_map.mp hm
  simp only [Frame.tag,xs,dg,←ok j,Prod.mk.injEq] at e
  apply legal
  refine ⟨j.1,List.mem_map.mpr ⟨j,hj,?_⟩,?_⟩
  · exact Prod.ext rfl (Prod.ext e.1 e.2.2)
  · simpa using inj e.2.1

theorem issue_same (l : List J) (j : J) (h : H) (ψ : State I) :
    undo V (j::l) h (QuantumChallengeCell.frame (V.pk j.1,h.1 j,V.salt j) (h.2.1 j) ψ) =
      undo V l h ψ := by
  ext ⟨z,d⟩
  exact congrArg (fun db => ψ (z,db))
    (QuantumChallengeCell.swap_twice (V.pk j.1,h.1 j,V.salt j) (h.2.1 j)
      (Frame.swaps (xs (dg V) V.salt h.1) h.2.1 l d))

theorem observe_same (l : List J) (h : H) (f : Z → Z) (o : Z) (ψ : State I) :
    Control.cut (fun w : I => (Sum.inl (f w.1) : Y)) (.inl o) (undo V l h ψ) =
      undo V l h (Measured.visible f ψ o) := by
  ext ⟨z,d⟩
  change (if (Sum.inl (f z) : Y) = .inl o then ψ (z,Frame.swaps (xs (dg V) V.salt h.1) h.2.1 l d) else 0) =
    (if f z = o then ψ (z,Frame.swaps (xs (dg V) V.salt h.1) h.2.1 l d) else 0)
  simp

theorem token_same (inj : Function.Injective V.pk) (h : H) (ok : Consistent V h)
    (l : List J) (i : Fin u) (ct : C) (s : S)
    (legal : ¬Plan.forbidden false V.pk (issued V l) i ct s) (o : Option X) (ψ : State I) :
    Control.cut (fun w : I => (Sum.inr (select V i ct s w) : Y)) (.inr o) (undo V l h ψ) =
      undo V l h (Online.part (select V i ct s) o ψ) := by
  ext ⟨z,d⟩
  let d' := Frame.swaps (xs (dg V) V.salt h.1) h.2.1 l d
  change (if (Sum.inr (select V i ct s (z,d)) : Y) = .inr o then ψ (z,d') else 0) =
    (if select V i ct s (z,d') = o then ψ (z,d') else 0)
  have hh : select V i ct s (z,d') = select V i ct s (z,d) := extract_same V inj h ok l i ct s legal (z,d)
  simp only [Sum.inr.injEq,hh]

inductive Paired : A → Prop where
  | done (E) : Paired (.done E)
  | gate (U) {a : A} : Paired a → Paired (.gate U a)
  | lane (p : Port X (R × M) Z) (f : Port (C × S × M) M Z) {a : A}
      (stable : ∀ y z, f.address (p.write y z) = f.address z) : Paired a → Paired (.pair p (.final f a))
  | observe (p) {a : Z → A} : (∀ o, Paired (a o)) → Paired (.observe p a)
  | challenge (j) {a : C × S × M → A} : (∀ o, Paired (a o)) → Paired (.challenge j a)
  | decap (i ct s) {a : Option M → A} : (∀ o, Paired (a o)) → Paired (.decap i ct s a)

variable [Fintype C]
def height : A → ℕ
  | .done _ => 0
  | .gate _ a | .pair _ a | .final _ a => height a
  | .observe _ a => Finset.univ.sup (fun o => height (a o)) + 1
  | .challenge _ a => Finset.univ.sup (fun o => height (a o))
  | .decap _ _ _ a => Finset.univ.sup (fun o => height (a o)) + 2

end
end Frodo.Security.SeedOnly.Transport
