import ReaderGuardRanges
import ReaderUpdate
import ReaderFresh

/-! A direct numeric scanner for the destination of one adaptive
transition. Only record and threshold offsets shift with suffix length. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet)
open NormalForm.BitCircuit
open Source.Adaptive.Readout Hardware
open Streaming.Formula (Item)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {U W C : ℕ → ℕ} {d : ℕ}
    (a : Source.Family p U W) (sz : Sizes U C)
    {s k m j : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}
    (src : Counter (packetInput p U C true) d s)
    (index : Counter (packetInput p U C true) d k)
    (bound : Counter (packetInput p U C true) d m)
    (dst : Counter (packetInput p U C true) d j)
    [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

def scanWrite (op : Source.Opcode p) (x : Fixed p) (y : Source.Reply p)
    (shift : Fin 3) (probe : Bool) (ct : Option (Source.Cipher p)) : Scan p U C d :=
  let g := formulaGates p
  let width := Fintype.card (Option (Source.Adaptive.Readout.Tag p))
  let pos := readUpdate a sz op x (readTarget a sz index) (readLeft a sz index)
    (readRight a sz index) (readUser a sz index) y
  let cursor := (portCount a sz d).add ((cutCount a d).add pos)
  Item.bind (readZone a sz bound dst) (fun z =>
    match z with
    | .port => Item.leaf g (src.add dst)
    | .halted => Item.bit g (Read.const false)
    | .cursor => Item.bit g (Read.same cursor dst)
    | .tag => Item.leaf g (src.add (dst.add (Counter.const (width*shift.val))))
    | .before => Item.leaf g (src.add (dst.add (Counter.const (2*width+(if probe then 1 else 0)))))
    | .rest => scanFresh a sz src index bound dst ct)

def scanMove (op : Source.Opcode p) (x : Fixed p) : Move p 0 1 1 → Scan p U C d
  | .halt t => scanStop a sz src bound dst t
  | .stay y => scanWrite a sz src index bound dst op x y 0 false none
  | .lane => scanWrite a sz src index bound dst op x (Source.idle p) 0 true none
  | .observe b => scanWrite a sz src index bound dst op x (b,(Source.idle p).2) 1 false none
  | .record _ ct ret => scanWrite a sz src index bound dst op x
      (false,Source.challengeBits (ct,ret)) 0 false (some ct)
  | .decap v => scanWrite a sz src index bound dst op x
      (false,Source.decapBits (some v)) 2 true none

def scanCell (op : Source.Opcode p) : Scan p U C d :=
  Item.bind (readFixed a sz index) (fun x => scanMove a sz src index bound dst op x (finiteMove op x))

variable (n : ℕ) (v : Packet p (U n) (C n)) (r : List ℕ)
    (z : Key p (W n) (U n) (C n)) (h : k n v r = Rank.position z)
    (i : Cell p (W n) (U n) (C n) (m n v r)) (e : j n v r = Rank.position i)

include h e in
theorem scanWrite_eq (op : Source.Opcode p) (y : Source.Reply p) (shift : Fin 3) (probe : Bool)
    (ct : Option (Source.Cipher p)) :
    (scanWrite a sz src index bound dst op (fixed z) y shift probe ct).val n v r =
      plan p (Device.consecutive (s n v r)) (Source.Adaptive.Readout.write
        (Source.updateState op z.1 y) shift probe
        (ct.map (fun b => ((z.1.user,z.2.2.2.1.getD 0),b))) i) := by
  rw [scanWrite,bind_val,e,bank_position]
  cases i with
  | port _ =>
    simp only [zone,Item.leaf,Item.ofScan,e,Source.Adaptive.Readout.write,plan,
      Device.consecutive,rank_port]
  | halted _ => rfl
  | cursor t =>
    simp only [zone,Item.bit,Item.ofScan,h,e,keyTarget_eq,keyLeft_eq,keyRight_eq,
      keyUser_eq,updateRank_eq,Source.Adaptive.Readout.write,plan,rank_cursor,
      Nat.add_right_inj,same_position]
  | tag l t =>
    simp only [zone,Item.leaf,Item.ofScan,e,Source.Adaptive.Readout.write,plan,
      Device.consecutive,rank_tag,bump]
    apply congrArg (Streaming.Formula.leaf (formulaGates p))
    ring
  | before l =>
    cases probe <;> simp only [zone,Item.leaf,Item.ofScan,e,Source.Adaptive.Readout.write,plan,
      Device.consecutive,rank_before,Bool.false_eq_true,ite_false,ite_true,
      Fin.val_castSucc,Fin.val_succ] <;>
      apply congrArg (Streaming.Formula.leaf (formulaGates p)) <;> ring
  | last | number _ _ | refusal _ _ =>
    exact scanFresh_eq a sz src index bound dst ct n v r z h
      (Source.updateState op z.1 y) shift probe _ e trivial

include h e in
theorem scanMove_eq (op : Source.Opcode p) (mv : Move p 0 1 1) :
    (scanMove a sz src index bound dst op (fixed z) mv).val n v r =
      plan p (Device.consecutive (s n v r)) (cell op z.1 i
        (widenMove (W n) z.1.user (z.2.2.2.1.getD 0) mv)) := by
  cases mv with
  | halt t => exact scanStop_eq a sz src bound dst n v r i e t
  | stay y => exact scanWrite_eq a sz src index bound dst n v r z h i e op y 0 false none
  | lane =>
    exact scanWrite_eq a sz src index bound dst n v r z h i e op
      (Source.idle p) 0 true none
  | observe b =>
    exact scanWrite_eq a sz src index bound dst n v r z h i e op
      (b,(Source.idle p).2) 1 false none
  | record _ ct ret =>
    exact scanWrite_eq a sz src index bound dst n v r z h i e op
      (false,Source.challengeBits (ct,ret)) 0 false (some ct)
  | decap t =>
    exact scanWrite_eq a sz src index bound dst n v r z h i e op
      (false,Source.decapBits (some t)) 2 true none

include h e in
theorem scanCell_eq (op : Source.Opcode p) :
    (scanCell a sz src index bound dst op).val n v r =
      plan p (Device.consecutive (s n v r)) (cell op z.1 i (Source.Adaptive.Readout.action op z)) := by
  rw [scanCell,bind_val,h,keyFixed_eq,← finiteMove_eq]
  exact scanMove_eq a sz src index bound dst n v r z h i e op (finiteMove op (fixed z))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Guard
