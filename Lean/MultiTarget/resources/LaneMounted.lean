import LaneLayout
import LanePhysicalClip
import LaneView
import LowFlag

/-! Reading the controlled common register as the panel and sparse storage
    used by the lane operation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
set_option maxRecDepth 9500
set_option maxHeartbeats 1150000
set_option pp.maxSteps 460
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout Physical Physical.Suffix
open AddressWire.Install (Moves)
open StructPort.Measured (coding)
open Source.Translate (spill)
open Figure5LimitedEncoding (bits)
variable {p : Profile} {n m w d : ℕ}
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "cx" => BitRecord.Select.direct p
local notation "s₀" => spill p
local notation "A" => addressWidth p
local notation "K" => StructPort.Route.extra (spill p)
local notation "ix₀" => StructPort.Route.ix (m+2) A s₀ K
local notation "SR" => StructPort.Route.wiresUsed m A s₀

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
local notation "B" => entryWidth p W
local notation "H" => 2*Q
local notation "S" => BitSparse.Packed.reserveSize p W Q (SynthField.need p W)
local notation "ℓ" => WideRead.Board.reserve p W U C Q
local notation "N" => Packed.Tick.Sweep.wires p W U C Q H
local notation "right" => PublicGen.Expr.eval X (Routing.right p) j
local notation "off" => PublicGen.Expr.eval X (Detector.offsetExpr p) j
local notation "hist" => PublicGen.Expr.eval X (Routing.history p) j
local notation "hw" => portWidth p
local notation "wd" => WideRead.Board.width p W U C Q S
local notation "frame₀" => WideRead.span p W Q S
local notation "tab" => tableWidth p A (2*(Q+Q))
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "J" => Coherent.Space p W Q (SynthField.need p W) ℓ
local notation "m₀" => Classical.arbitrary (Field p)
local notation "blank" => Physical.emptyEntry p W


local notation "L" => layout a sz j
local notation "target" => Label p W H
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q (SynthField.need p W) ℓ («d»:=H) le_rfl
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o x => Detector.link a sz j z (cleanAt (opv o) x)
local notation "vis" => Control.visible (Base p W) (Entry p W) H
local notation "frame" => fun x : target => Prod.fst (Source.view p W (Prod.fst (Prod.snd (vis x))))
attribute [local irreducible] placeWidth WideRead.Board.tailWidth AddressWire.Bridge.exchange
local notation "table₀" => off+(hw+(Source.Translate.width p W+(1+8*p.secBytes)))
local notation "aux₀" => hist + H*B
local notation "phys" => AddressWire.Space p (D+1)


open FreeDetect (clear)
local notation "M" => count p Q
local notation "subtab" => tableWidth p A M

def regAt (o : O) (e : Bool) (x : target) : Register p (D+1) :=
  (Low.flagged a sz j z o x e).2

private theorem panel_bound (p : Profile) : Panel.raw p < Panel.width p := by
  unfold Panel.width Panel.size BitSparse.Packed.localSize
  omega

private theorem panel_value (e : Bool) (f : Source.Frame p) (i : Fin (Panel.width p)) :
    (Panel.input e f).2 i =
      if h : i.val < Panel.raw p then
        concat (portCode p (Source.Translate.divide p f).1,(Source.Translate.divide p f).2) ⟨i.val,h⟩
      else if i.val = Panel.raw p then e else false := by
  refine Fin.addCases ?_ ?_ i
  · intro r
    refine Fin.addCases ?_ ?_ r
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro t
        simp only [Panel.input,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,Panel.data,
          HeaderGate.lo,low,Fin.val_castAdd,dite_eq_left t.isLt]
      · intro t
        refine Fin.addCases ?_ ?_ t
        · intro v
          simp only [Panel.input,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,Panel.data,
            HeaderGate.lo,high,low,Fin.val_castAdd,Fin.val_natAdd]
          split_ifs <;> first | rfl | omega
        · intro v
          simp only [Panel.input,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,Panel.data,
            HeaderGate.lo,high,Fin.val_castAdd,Fin.val_natAdd]
          split_ifs <;> first | rfl | omega
    · intro t
      simp only [Panel.input,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,
        HeaderGate.lo,HeaderGate.hi,Fin.val_castAdd,Fin.val_natAdd,Panel.size]
      split_ifs <;> first | rfl | omega
  · intro t
    simp only [Panel.input,BitSparse.Packed.pad,HeaderGate.pack,HeaderGate.packed,
      HeaderGate.hi,Fin.val_natAdd,Panel.size]
    split_ifs <;> first | rfl | omega

private theorem face_pos (i : Fin (Panel.width p)) :
    ((L).face i).val = if i.val < Panel.raw p then off+i.val else hw+(i.val-Panel.raw p) := rfl

private theorem flag_pos :
    (L).face ⟨Panel.raw p,panel_bound p⟩ = Low.enable a sz j := by
  apply Fin.ext
  rw [face_pos]
  change (if Panel.raw p < Panel.raw p then off+Panel.raw p else hw+(Panel.raw p-Panel.raw p)) = hw+0
  simp

private theorem reg_other (o : O) (e : Bool) (x : target) (k : Fin (D+1))
    (ne : k ≠ Low.enable a sz j) : (regAt a sz j z o e x).2 k = (pt o x).2.2 k :=
  HeaderGate.other _ _ ne

private theorem reg_scratch (o : O) (e : Bool) (x : target) (k : Fin (D+1))
    (r : Fin N) (hr : k.val = hw+r.val) :
    (regAt a sz j z o e x).2 k = if r.val = 0 then e else false := by
  split
  · next h =>
      have eq : k = Low.enable a sz j := Fin.ext (by rw [hr,h]; rfl)
      simp only [eq]
      exact Low.flag_read a sz j z o x e
  · next h =>
      have ne : k ≠ Low.enable a sz j := by
        intro eq
        have he : k.val = hw+0 := congrArg Fin.val eq
        exact h (Nat.add_left_cancel (hr.symm.trans he))
      rw [reg_other a sz j z o e x k ne,show k = Low.scratch a sz j r from Fin.ext hr]
      exact Low.scratch_read a sz j z (clear p,Free.blank p U,cleanAt (opv o) x) r

private theorem reg_panel (o : O) (e : Bool) (x : target) (i : Fin (Panel.width p)) :
    (regAt a sz j z o e x).2 ((L).face i) = (Panel.input e (frameAt x)).2 i := by
  rw [panel_value]
  by_cases h : i.val < Panel.raw p
  · have ne : (L).face i ≠ Low.enable a sz j := by
      rw [← flag_pos a sz j]
      intro eq
      exact h.ne (congrArg Fin.val ((L).face.injective eq))
    rw [dite_eq_left h,reg_other a sz j z o e x _ ne]
    exact raw_at a sz j z o x ⟨i.val,h⟩ _ ((face_pos a sz j i).trans (ite_eq_left h))
  · have size := panel_room p W U C Q
    let r : Fin N := ⟨i.val-Panel.raw p,by omega⟩
    rw [dite_eq_right h,reg_scratch a sz j z o e x _ r ((face_pos a sz j i).trans (ite_eq_right h))]
    have eq : r.val = 0 ↔ i.val = Panel.raw p := by dsimp [r]; omega
    simp only [eq]


private theorem outside_slice {k n t : ℕ} (miss : ∀ i : Fin n, t+i.val ≠ k) :
    k < t ∨ t+n ≤ k := by
  by_contra h
  exact miss ⟨k-t,by omega⟩ (by change t+(k-t) = k; omega)

private theorem reg_same (o : O) (e : Bool) (x y : target)
    (records_eq : Physical.records blank H x = Physical.records blank H y)
    (reply_eq : (vis x).1 = (vis y).1)
    (work_eq : (vis x).2.1.2.2.2 = (vis y).2.1.2.2.2)
    (k : Fin (D+1)) (out : ∀ i, (L).face i ≠ k) (none : ∀ i, (L).pin (.cell i) ≠ k) :
    (regAt a sz j z o e x).2 k = (regAt a sz j z o e y).2 k := by
  have ne : k ≠ Low.enable a sz j := by rw [← flag_pos a sz j]; exact (out _).symm
  rw [reg_other a sz j z o e x k ne,reg_other a sz j z o e y k ne]
  apply clipped_spectator a sz j z o x y records_eq reply_eq work_eq
  · apply outside_slice
    intro i hit
    let t : Fin (Panel.width p) := ⟨i.val,i.isLt.trans (panel_bound p)⟩
    exact out t (Fin.ext ((face_pos a sz j t).trans ((ite_eq_left i.isLt).trans hit)))
  · apply outside_slice
    intro i hit
    let t := (tableIndex M A s₀).symm i
    apply none t
    apply Fin.ext
    change table₀ + (tableIndex M A s₀ t).val = _
    rw [show tableIndex M A s₀ t = i from Equiv.apply_symm_apply _ _]
    exact hit

theorem mounted (o : O) (e : Bool) : Ready (L) e (regAt a sz j z o e) where
  header _ := rfl
  panel := reg_panel a sz j z o e
  cell x i := by
    have ne : (L).pin (.cell i) ≠ Low.enable a sz j := by
      rw [← flag_pos a sz j]
      exact (Layout.out_cell i _).symm
    rw [reg_other a sz j z o e x _ ne]
    have read := clipped_table_at a sz j z o x (tableIndex M A s₀ i) ((L).pin (.cell i)) rfl
    exact read.trans (congrArg (rowBank cx M (vis x).2.2) ((tableIndex M A s₀).symm_apply_apply i))
  space x i := by
    have ne : (L).pin (.aux i) ≠ Low.enable a sz j := by
      rw [← flag_pos a sz j]
      exact (Layout.out_aux i _).symm
    rw [reg_other a sz j z o e x _ ne]
    apply spare_at
    · exact Nat.le_add_right _ _
    · exact Nat.add_lt_add_left (((Fintype.equivFin (Extra p M) i).isLt).trans_le (aux_room p W Q)) _
  tmp x := by
    let r : Fin N := ⟨Panel.width p,panel_room p W U C Q⟩
    have h : r.val ≠ 0 := (Nat.zero_le _ |>.trans_lt (panel_bound p)).ne'
    rw [reg_scratch a sz j z o e x _ r rfl,ite_eq_right h]
  same := reg_same a sz j z o e

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
