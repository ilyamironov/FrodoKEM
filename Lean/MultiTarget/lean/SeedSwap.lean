import SeedOnly
import SecurityProofs.Quantum.RewindUnitary
import SecurityProofs.Quantum.RewindPotential

/-! Physical simulation after replacing each challenge seed read by a fresh
draw and retaining the corresponding cell permutation. The returned challenge
keys are explicit arguments so that both subsequent table exchanges are global. -/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Rewind.Online QuantumChallengeCell
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 3000

variable {D M S R C Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

def response (T : Tables u D M S C M) (pk : Fin u → D)
    (i : Fin u) (ct : C) (s : S) (a : Option (D × M × S)) : M :=
  T.final (ct,s,(a.map fun x => T.pre (pk i,x.2.1,s)).getD (T.fallback i))

def swapped (T : Tables u D M S C M) (pk : Fin u → D) (salt : Slot u c → S)
    (m : Slot u c → M) (r : Slot u c → R) (keys : Slot u c → M) (enc : D → M → R → C) :
    Code u c D M S R C M Z → History u C S → Ket (D × M × S) R Z → ℝ
  | .done E, _, v => QROM.acceptMass (E ×ˢ Finset.univ) v
  | .gate U a, l, v => swapped T pk salt m r keys enc a l (compute U v)
  | .pair p a, l, v =>
    swapped T pk salt m r keys enc a l (Rewind.Frame.gRead (seedPort T.pre p) v)
  | .final p a, l, v => swapped T pk salt m r keys enc a l (compute (fixedQuery p T.final) v)
  | .observe p a, l, v =>
    ∑ o, swapped T pk salt m r keys enc (a o) l (Measured.visible p v o)
  | .challenge j a, l, v =>
    let ct := enc (pk j.1) (m j) (r j)
    swapped T pk salt m r keys enc (a (ct,salt j,keys j)) ((j.1,ct,salt j)::l)
      (frame (pk j.1,m j,salt j) (r j) v)
  | .decap i ct s a, l, v =>
    if Plan.forbidden false pk l i ct s then swapped T pk salt m r keys enc (a none) l v else
      letI : DecidableEq (D × M × S) := Classical.typeDecidableEq _
      ∑ x, swapped T pk salt m r keys enc (a (some (response T pk i ct s x))) l
        (part (fun zd => QuantumExtract.extraction (fibers enc (pk i) ct s) zd.2) x v)

def keysFor (T : Tables u D M S C M) (pk : Fin u → D) (salt : Slot u c → S)
    (m : Slot u c → M) (r : Slot u c → R) (dummy : Slot u c → M)
    (b : Bool) (enc : D → M → R → C) (j : Slot u c) : M :=
  if b then T.hash (pk j.1,m j,enc (pk j.1) (m j) (r j),salt j) else dummy j

end
end Frodo.Security.SeedOnly
