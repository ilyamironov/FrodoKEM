import LanePhysical

/-! Changing the source frame and sparse database preserves all other wires. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 720000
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
local notation "hw" => portWidth p
local notation "wd" => WideRead.Board.width p W U C Q S
local notation "frame₀" => WideRead.span p W Q S
local notation "tab" => tableWidth p A (2*(Q+Q))
local notation "F₀" => Coherent.Pins.Code p W U Q
local notation "J" => Coherent.Space p W Q (SynthField.need p W) ℓ
local notation "m₀" => Classical.arbitrary (Field p)
local notation "blank" => Physical.emptyEntry p W

local notation "address" => Detector.wires a sz j
local notation "L" => BitSparse.frame cx W Q S (d:=H) le_rfl
local notation "target" => Label p W H
local notation "cleanAt" => SelectScan.clean (u:=U) (p:=p) W cx Q (SynthField.need p W) ℓ («d»:=H) le_rfl
local notation "opv" => Pulse.Payload.encode (p:=p) (w:=W) (u:=U) (4*Q)
local notation "O" => Pulse.Output p W U
local notation "pt" => fun o x => Detector.link a sz j z (cleanAt (opv o) x)
local notation "vis" => Control.visible (Base p W) (Entry p W) H
local notation "frame" => fun x : target => Prod.fst (Source.view p W (Prod.fst (Prod.snd (vis x))))
local notation "table₀" => off+(hw+(Source.Translate.width p W+(1+8*p.secBytes)))

set_option linter.unusedSectionVars false
attribute [local irreducible] placeWidth WideRead.Board.tailWidth

open private SelectWrite.left_stable from SelectWriteView
open SelectWrite (Stable)

private theorem frame_only {a b w u : ℕ} (f g : Bits a) (s t : Bits b) (x : Bits w)
    (y : Bits u) :
    Stable 0 (a+b) (concat (f,concat (concat (s,x),y))) (concat (g,concat (concat (t,x),y))) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j h
    rw [Fin.val_castAdd] at h
    omega
  · intro j h
    rw [Fin.val_natAdd] at h
    rw [high,high]
    exact Stable.tail y (Stable.tail x (Stable.full s t)) _ (by omega)

private theorem packet {s w l b t m : ℕ} (r r' : Header p) (f g : Bits s)
    (work : Bits w) (v : Bits 1) (tag : Bits b) (x y : Bits t)
    (last : Bits m) (padding : Bits l) (i : Fin (portWidth p+(s+w+(1+(b+(t+m))+1))+l))
    (outside_frame : portWidth p+s ≤ i.val)
    (outside_table : i.val < portWidth p+(s+w+(1+b)) ∨
      portWidth p+(s+w+(1+b))+t ≤ i.val) :
    concat (UniformGate.binary p _ (r,concat (concat (f,work),concat (concat (v,concat
      (tag,concat (x,last))),fun _ : Fin 1 => false))),padding) i =
    concat (UniformGate.binary p _ (r',concat (concat (g,work),concat (concat (v,concat
      (tag,concat (y,last))),fun _ : Fin 1 => false))),padding) i := by
  let rest := concat (concat (v,concat (tag,concat (x,last))),fun _ : Fin 1 => false)
  have a := Stable.tail padding
    (frame_only (portCode p r) (portCode p r') f g work rest) i (Or.inr (by omega))
  have t₀ := Stable.tail padding (Stable.head (portCode p r') (Stable.head (concat (g,work))
    (Stable.tail (fun _ : Fin 1 => false) (Stable.head v (Stable.head tag
      (Stable.tail last (Stable.full x y))))))) i (by omega)
  exact a.trans t₀

private theorem inside (w u c q k : ℕ) (x y : Label p w (2*q))
    (records_eq : Physical.records (Physical.emptyEntry p w) (2*q) x =
      Physical.records (Physical.emptyEntry p w) (2*q) y)
    (reply_eq : (Control.visible _ _ (2*q) x).1 = (Control.visible _ _ (2*q) y).1)
    (work_eq : (Control.visible _ _ (2*q) x).2.1.2.2.2 =
      (Control.visible _ _ (2*q) y).2.1.2.2.2)
    (i : Fin (WideRead.Board.width p w u c q k+1))
    (outside_frame : portWidth p+Source.Translate.spill p ≤ i.val)
    (outside_table : i.val < portWidth p+(Source.Translate.width p w+(1+8*p.secBytes)) ∨
      portWidth p+(Source.Translate.width p w+(1+8*p.secBytes))+
      tableWidth p (addressWidth p) (2*(q+q)) ≤ i.val) :
    let l := BitSparse.frame (BitRecord.Select.direct p) w q k (d:=2*q) le_rfl
    (WideRead.Board.before w u c q k (l.label x)).2 i =
    (WideRead.Board.before w u c q k (l.label y)).2 i := by
  simp only [WideRead.Board.before,Fetch.view,Equiv.coe_fn_mk,BitSparse.frame,Physical.layout,
    Physical.label,Physical.extras,Source.Translate.reorder,Source.Translate.extend,Source.view,
    Equiv.trans_apply,records_eq,reply_eq,work_eq]
  exact packet (s:=Source.Translate.spill p) (w:=w+1) (l:=WideRead.Board.reserve p w u c q+1)
    (b:=8*p.secBytes) (t:=tableWidth p (addressWidth p) (2*(q+q)))
    (m:=2*q*entryWidth p w+k) _ _ _ _ _ _ _ _ _ _ _ i outside_frame outside_table

theorem spectator (o : O) (x y : target)
    (records_eq : Physical.records blank H x = Physical.records blank H y)
    (reply_eq : (vis x).1 = (vis y).1)
    (work_eq : (vis x).2.1.2.2.2 = (vis y).2.1.2.2.2)
    (k : Fin (D+1)) (not_raw : k.val < off ∨ off+(hw+Source.Translate.spill p) ≤ k.val)
    (not_table : k.val < table₀ ∨ table₀+tab ≤ k.val) :
    (pt o x).2.2 k = (pt o y).2.2 k := by
  by_cases here : ∃ i, address i = k
  · obtain ⟨i,rfl⟩ := here
    rw [data_at,data_at]
    rw [Detector.wires_val] at not_raw not_table
    exact inside W U C Q S x y records_eq reply_eq work_eq i (by omega) (by omega)
  exact SelectWrite.left_stable a sz j z (Free.zero p U) (SynthScan.zero p (2*(Q+Q)+2))
    (fun _ => false) (opv o) ((L).label x) ((L).label y) k (not_exists.mp here)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane
