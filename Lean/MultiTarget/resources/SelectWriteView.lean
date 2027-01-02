import MonitorDataWires
import MonitorBoardStartFrame

/-! A scan may have live flags and addresses outside the detector interval.
Changing a history row has no effect on these spectators. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout Physical
open FreeDetect (Port clear)
open Physical.Suffix
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

variable {users widths caps : ℕ → ℕ} (a : Source.Family p users widths)
    (sz : Sizes users caps) [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)]
    (j : ℕ) (z : Packet p (users j) (caps j))
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "C" => caps j
local notation "X" => PublicGen.ofFamily a sz
local notation "D" => placeWidth a sz j
local notation "A" => addressWidth p
local notation "B" => entryWidth p W
local notation "H" => 2*Q
local notation "S" => BitSparse.Packed.reserveSize p W Q (SynthField.need p W)
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q H
local notation "cx" => BitRecord.Select.direct p
local notation "right" => PublicGen.Expr.eval X (Routing.right p) j
local notation "off" => PublicGen.Expr.eval X (Detector.offsetExpr p) j
local notation "hist" => PublicGen.Expr.eval X (Routing.history p) j
local notation "pt" => portWidth p
local notation "wd" => WideRead.Board.width p W U C Q S
local notation "frame₀" => WideRead.span p W Q S
local notation "tab" => tableWidth p A (2*(Q+Q))
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "J" => Coherent.Space p W Q (SynthField.need p W) ℓ
local notation "m₀" => Classical.arbitrary (Field p)
local notation "blank" => Physical.emptyEntry p W

variable (ext : Aux p (users j))
    (flags : SynthScan.Scratch p (2*(a.uniform.time j+a.uniform.time j)+2))
    (pick : Val (addressWidth p) → Bool)
    (v : Coherent.Pins.Code p (widths j) (users j) (a.uniform.time j) → Bool)
local notation "front" => fun r : Register p frame₀ =>
  (initial p N,ext,clear p,(flags,pick,v,(fun _ : Fin (rowBits p) => false),Wide.Common.embed ℓ r))
local notation "load" => fun r : Register p frame₀ => Wired.embed a sz j z (front r)
local notation "address" => Detector.wires a sz j
local notation "L" => BitSparse.frame cx W Q S (d:=H) le_rfl
local notation "target" => Label p W H
local notation "read" => fun x : target => load (Assembly.Layout.label L x)
local notation "prefix" => pt+(Source.Translate.width p W+(1+(8*p.secBytes+tab)))

set_option linter.unusedSectionVars false
open private Detector.SamePrefix Detector.SamePrefix.left Detector.SamePrefix.resize
  Detector.same_tail from MonitorBoardStartFrame

theorem before (r : Register p frame₀) (i : Fin (wd+1)) :
    (load r).2.2 (address i) = (WideRead.Board.before W U C Q S r).2 i := by
  have h := Detector.read a sz j z (front r) i
  exact h.trans (congrFun (congrArg Prod.snd (Detector.placed_board a j (caps:=caps) r)) i)

attribute [local irreducible] placeWidth WideRead.Board.tailWidth

private theorem pieces (w u q l s n : ℕ) (ext' : Aux p u)
    (flags' : SynthScan.Scratch p (2*(q+q)+2)) (pick' : Val (addressWidth p) → Bool)
    (v' : Coherent.Pins.Code p w u q → Bool) (r t : Register p s) :
    Detector.SamePrefix (Compact.Placement.packBoard p w u q l s n)
      (initial p n,ext',clear p,flags',pick',v',(fun _ => false),Wide.Common.embed l r)
      (initial p n,ext',clear p,flags',pick',v',(fun _ => false),Wide.Common.embed l t)
      ((portWidth p+s+l)+1) := by
  dsimp only [Compact.Placement.packBoard]
  iterate 7 refine Detector.SamePrefix.left _ rfl ?_
  intro i hi
  exact (Detector.same_tail p s l r i hi).trans
    (Detector.same_tail p s l t i hi).symm

private theorem common (r s : Register p frame₀) :
    Detector.SamePrefix (layoutBoard a sz j) (front r) (front s) (wd+1) := by
  unfold layoutBoard
  apply Detector.SamePrefix.resize
  dsimp only [WideRead.Board.width,Shadow.raw,WideRead.Board.reserve]
  exact pieces W U Q ℓ frame₀ N ext flags pick v r s

private theorem left_stable (r s : Register p frame₀) (k : Fin (D+1))
    (out : ∀ i, address i ≠ k) :
    (load r).2.2 k = (load s).2.2 k := by
  have h := Detector.decomposition a sz j
  change concat ((fun l => xor ((layoutBoard a sz j).put (front r) l)
    ((layoutBoard a sz j).put (run a sz j z).initial l)),fun _ : Fin 1 => false) k =
    concat ((fun l => xor ((layoutBoard a sz j).put (front s) l)
    ((layoutBoard a sz j).put (run a sz j z).initial l)),fun _ : Fin 1 => false) k
  revert out
  refine Fin.addCases (m:=D) (n:=1) ?_ ?_ k
  · intro i outside
    have small : i.val+(wd+1) < D := by
      by_contra hn
      let t : Fin (wd+1) := ⟨i.val-off,by omega⟩
      apply outside t
      apply Fin.ext
      rw [Detector.wires_val,Fin.val_castAdd]
      dsimp only [t]
      omega
    rw [low,low,common a sz j ext flags pick v r s i small]
  · intro i _
    rw [high,high]

def Stable {k : ℕ} (start size : ℕ) (x y : Bits k) :=
  ∀ i : Fin k, i.val < start ∨ start+size ≤ i.val → x i = y i

theorem Stable.head {l k start size : ℕ} {x y : Bits k} (z : Bits l) (e : Stable start size x y) :
    Stable (l+start) size (concat (z,x)) (concat (z,y)) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a _
    rw [low,low]
  · intro a h
    rw [Fin.val_natAdd] at h
    rw [high,high,e _ (by omega)]

theorem Stable.tail {l k start size : ℕ} {x y : Bits k} (z : Bits l) (e : Stable start size x y) :
    Stable start size (concat (x,z)) (concat (y,z)) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a h
    rw [Fin.val_castAdd] at h
    rw [low,low,e _ h]
  · intro a _
    rw [high,high]

theorem Stable.full (x y : Bits b) : Stable 0 b x y := by
  intro i hi
  omega

private theorem packet {m k t l b g : ℕ} (f : Register p m) (v : Bits 1) (tag : Bits k)
    (table : Bits t) (x y : Bits b) (work : Bits g) (padding : Bits (l+1)) :
    Stable (portWidth p+(m+(1+(k+t)))) b
      (concat (binary p _ (f.1,concat (f.2,concat (concat (v,concat (tag,concat (table,
        concat (x,work)))),fun _ : Fin 1 => false))),padding))
      (concat (binary p _ (f.1,concat (f.2,concat (concat (v,concat (tag,concat (table,
        concat (y,work)))),fun _ : Fin 1 => false))),padding)) := by
  exact Stable.tail padding (Stable.head (portCode p f.1) (Stable.head f.2
    (Stable.tail (fun _ : Fin 1 => false) (Stable.head v (Stable.head tag
      (Stable.head table (Stable.tail work (Stable.full x y))))))))

private theorem field (w u c q k : ℕ) (x y : Label p w (2*q))
    (same : Control.visible _ _ (2*q) x = Control.visible _ _ (2*q) y) :
    let base := portWidth p+(Source.Translate.width p w+
      (1+(8*p.secBytes+tableWidth p (addressWidth p) (2*(q+q)))))
    let l := BitSparse.frame (BitRecord.Select.direct p) w q k (d:=2*q) le_rfl
    Stable base (2*q*entryWidth p w) (WideRead.Board.before w u c q k (l.label x)).2
      (WideRead.Board.before w u c q k (l.label y)).2 := by
  simp only [WideRead.Board.before,Fetch.view,Equiv.coe_fn_mk,BitSparse.frame,Physical.layout,
    Physical.label,Physical.extras,same]
  exact packet (m:=Source.Translate.width p w) (l:=WideRead.Board.reserve p w u c q)
    (k:=8*p.secBytes) (t:=tableWidth p (addressWidth p) (2*(q+q)))
    (b:=2*q*entryWidth p w) (g:=k) (Source.Translate.reorder p w (Control.visible _ _ (2*q) y).2.1)
    _ _ _ _ _ _ _

theorem off_history (x y : target) (same : Control.visible _ _ H x = Control.visible _ _ H y) :
    Stable hist (H*B) (read x).2.2 (read y).2.2 := by
  intro k out
  by_cases here : ∃ i, address i = k
  · obtain ⟨i,rfl⟩ := here
    rw [before,before]
    apply field W U C Q S x y same
    change _ < off+prefix ∨ off+prefix+_ ≤ _ at out
    rw [Detector.wires_val] at out
    omega
  exact left_stable a sz j z ext flags pick v _ _ k (not_exists.mp here)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.SelectWrite
