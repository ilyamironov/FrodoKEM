import MonitorPrintCost
import MonitorBoard
import PublicGenSelector

/-! Place a local gate reader on an interval of the common work tape.
An unused B or C field must stay zero. A used wire numbered zero
must move along with the other wires, so the test is on the opcode. -/
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (fields missing)
open AddressWire (Instr)
open AddressWire.Binary (encode)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {U C W V O : ℕ → ℕ} {d n m a : ℕ}

theorem code_legacy (f : Fin n ↪ Fin (m+1)) (xs : List (Op p n)) :
    encode (AddressWire.Install.code f (xs.map Instr.legacy)) = legacy (Placement.lift f xs) := by
  simp only [AddressWire.Install.code,legacy,Placement.lift,List.map_map]
  rfl

theorem code_local (f : Fin n ↪ Fin (m+1)) (xs : List (Local (Header p) n)) :
    encode (AddressWire.Install.code f ((xs.map Op.localGate).map Instr.legacy)) =
      legacy ((xs.map (Placement.wire f)).map Op.localGate) := by
  rw [code_legacy,Placement.lift,List.map_map,List.map_map]
  rfl

private def used : UniformCircuit.Routine.Streaming.Part (Token p) → Token p → ℕ
  | .a, _ => 1
  | .b, (.cx,_) | .b, (.ccx,_) => 1
  | .c, (.ccx,_) => 1
  | _, _ => 0

private theorem projected (f : Fin n ↪ Fin (m+1)) (eq : ∀ i, (f i).val = a + i.val)
    (j : UniformCircuit.Routine.Streaming.Part (Token p)) (g : Local (Header p) n) :
    (if decide (0 < used j (Selector.erase g).2.2.2) then
      a + j.project (Selector.erase g) else j.project (Selector.erase g)) =
      j.project (fields (Placement.wire f g)) := by
  cases n with
  | zero => cases g <;> exact Fin.elim0 (by assumption)
  | succ n =>
    cases j <;> cases g <;> simp only [Selector.erase,SynthReader.Gate.parts,fields,
      Placement.wire,PulseEmit.wireA,PulseEmit.wireB,PulseEmit.wireC,PulseEmit.code,
      UniformCircuit.Routine.Streaming.Part.project,eq] <;> rfl

variable (f : ∀ i, Fin (W i) ↪ Fin (V i+1))
    (eq : ∀ i j, (f i j).val = O i + j.val)
    (offset : Counter (PacketBits p U C) d (fun i _ _ => O i))
    (g : ∀ i, Packet p (U i) (C i) → List ℕ → List (Local (Header p) (W i)))
    (b : Indexed (PacketBits p U C) d (missing p) (fun i z r => (g i z r).map Selector.erase))

private def shiftedColumn (j : UniformCircuit.Routine.Streaming.Part (Token p)) :
    Column (PacketBits p U C) d (j.project (0,0,0,missing p)) (fun i z r =>
      (((g i z r).map (Placement.wire (f i))).map fields).map j.project) := {
    count := b.count.congr (by intros; simp only [List.length_map])
    cell :=
      let valid := Read.lt Column.pos b.count.weaken
      let changeWire := Read.lt (Counter.const 0) (b.number (.tag (used j)))
      let val := b.number j
      let out := changeWire.chooseCounter (offset.weaken.add val) val
      (valid.chooseCounter out (Counter.const (j.project (0,0,0,missing p)))).congr (by
        intro i z r _
        simp only [List.length_map,Indexed.atPos,List.getElem?_map]
        by_cases h : atReg 0 r < (g i z r.tail).length
        · simp only [h,decide_true,ite_true,List.getElem?_eq_getElem h,
            Option.map_some,Option.getD_some,UniformCircuit.Routine.Streaming.Part.project]
          exact projected (f i) (eq i) j _
        · simp [h]) }

private theorem tag_eq (f : Fin n ↪ Fin (m+1)) (read : Token p → ℕ)
    (g : Local (Header p) n) :
    (UniformCircuit.Routine.Streaming.Part.tag read).project (Selector.erase g) =
      (UniformCircuit.Routine.Streaming.Part.tag read).project (fields (Placement.wire f g)) := by
  cases n with
  | zero => cases g <;> exact Fin.elim0 (by assumption)
  | succ n => cases g <;> rfl

/-- Literal bits can be read directly. Their projected column is
unchanged by the placement, even for the default out-of-range value. -/
def placeIndex :
    Indexed (PacketBits p U C) d (missing p) (fun i z r =>
      ((g i z r).map (Placement.wire (f i))).map fields) where
  proj j := by
    cases j with
    | tag read =>
      exact (b.proj (.tag read)).congr (by
        intro i z r _
        simp only [List.map_map]
        exact List.map_congr_left (fun x _ => tag_eq (f i) read x))
    | _ => exact shiftedColumn f eq offset g b _

def emitAt : Script (PacketBits p U C) d (fun i z r =>
    encode (AddressWire.Install.code (f i) (((g i z r).map Op.localGate).map Instr.legacy))) :=
  (emit (g:=fun i z r => (g i z r).map (Placement.wire (f i))) (placeIndex f eq offset g b)).congr
    (fun i z r _ => (code_local (f i) (g i z r)).symm)

/-- Pricing after placement includes both the opcode tests for dead
operands and the counter that adds the physical offset. -/
theorem emitAt_bound (i R : ℕ) :
    AddressWire.Print.meter (emitAt f eq offset g b) i R ≤
      emitCost (placeIndex f eq offset g b) i R := by
  rw [emitAt,AddressWire.Print.meter_congr]
  exact emit_bound (g:=fun i z r => (g i z r).map (Placement.wire (f i)))
    (placeIndex f eq offset g b) i R

theorem emitAt_poly {R : ℕ → ℕ} (h : Poly R) :
    Poly fun i => AddressWire.Print.meter (emitAt f eq offset g b) i (R i) :=
  (emitCost_poly (placeIndex f eq offset g b) h).of_le
    (fun i => emitAt_bound f eq offset g b i (R i))

end
end Frodo.Security.SeedOnly.UniformGate.PublicGen.MonitorPrint
