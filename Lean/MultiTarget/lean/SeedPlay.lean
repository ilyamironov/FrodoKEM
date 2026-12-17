import SeedGeneral
import SecurityProofs.Quantum.GHS5.Compressed
import SecurityProofs.Quantum.RewindAverage

/-! The same measured interaction with either honest challenge reads or
fresh independent labels. Only unused slots can influence a continuation. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online
open QuantumChallengeCell (emptyInit emptyInit_unit frame sampleFrame)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

open Finset
set_option warn.classDefReducibility false
attribute [local instance 2000] Classical.typeDecidableEq

variable (T : Tables u D M S C M) (pk : Fin u → D) (enc : D → M → R → C)

variable (dummy : GHS5.Slot u c → M) (b : Bool) (z : R)

def answer (j : GHS5.Slot u c) (p : M × S) (y : R) : C × S × M :=
  let ct := enc (pk j.1) p.1 y
  (ct,p.2, if b then T.hash (pk j.1,p.1,ct,p.2) else dummy j)

def step (swap : Bool) (j : GHS5.Slot u c) (p : M × S) (y : R) (v : Ket (D × M × S) R Z) :=
  if swap then sampleFrame (pk j.1,p) y v else honest (pk j.1,p) z y v

def play (swap : Bool) (t : GHS5.Slot u c → M × S) :
    (Code u c D M S R C M Z) → (History u C S) → (Ket (D × M × S) R Z) → ℝ
  | .done E, _, v => QROM.acceptMass (E ×ˢ Finset.univ) v
  | .gate U a, l, v => play swap t a l (compute U v)
  | .pair p a, l, v => play swap t a l (Rewind.Frame.gRead (seedPort T.pre p) v)
  | .final p a, l, v => play swap t a l (compute (fixedQuery p T.final) v)
  | .observe p a, l, v => ∑ o, play swap t (a o) l (Measured.visible p v o)
  | .challenge j a, l, v =>
    ∑ y, let out := answer T pk enc dummy b j (t j) y
         play swap t (a out) ((j.1,out.1,(t j).2)::l) (step pk z swap j (t j) y v)
  | .decap i ct s a, l, v =>
    if Plan.forbidden false pk l i ct s then play swap t (a none) l v else
      ∑ x, play swap t (a (some (response T pk i ct s x))) l
        (part (fun zd => QuantumExtract.extraction (fibers enc (pk i) ct s) zd.2) x v)

def roll (swap : Bool) :
    (Code u c D M S R C M Z) → (History u C S) → (Ket (D × M × S) R Z) → ℝ
  | .done E, _, v => QROM.acceptMass (E ×ˢ Finset.univ) v
  | .gate U a, l, v => roll swap a l (compute U v)
  | .pair p a, l, v => roll swap a l (Rewind.Frame.gRead (seedPort T.pre p) v)
  | .final p a, l, v => roll swap a l (compute (fixedQuery p T.final) v)
  | .observe p a, l, v => ∑ o, roll swap (a o) l (Measured.visible p v o)
  | .challenge j a, l, v =>
    (∑ p : M × S, ∑ y, let out := answer T pk enc dummy b j p y;
                        roll swap (a out) ((j.1,out.1,p.2)::l) (step pk z swap j p y v)) /
      Fintype.card (M × S)
  | .decap i ct s a, l, v =>
    if Plan.forbidden false pk l i ct s then roll swap (a none) l v else
      ∑ x, roll swap (a (some (response T pk i ct s x))) l
        (part (fun zd => QuantumExtract.extraction (fibers enc (pk i) ct s) zd.2) x v)

end
end Frodo.Security.SeedOnly
