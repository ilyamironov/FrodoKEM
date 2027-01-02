import SynthEffect
import SynthScanBoard
import SynthScan
import SynthFieldSelection
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
variable {p : Profile} {w n q d k u c : ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
open Physical
open QuantumDecapInstrument.Sequence
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  from SecurityProofs.Quantum.MeasuredParallel
open private Branch.large Branch.switch from BranchLower
open BitSparse.Packed (reserveSize Step)
open Wide.Common (layout)
open Wide.Common.Direct (execute)
variable (cx : Address (Derive p) (addressWidth p)) (w q k l : ℕ) (le : d ≤ 2*q) {t : ℕ}
    (coin : Coins p t) (T : Table p)
local notation "S" => reserveSize p w q k
local notation "H" => PrivateCoins.eval coin
local notation "E" => layout cx w q S l le
local notation "B" => 2*(q+q)+1

local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Pins.Code p w u q) := Classical.typeDecidableEq _
variable [NeZero u] [NeZero c] (z : Packet p u c) (ok : BitRecord.Select.Aligned cx)
    (hk : SynthField.need p w ≤ k)
local notation "V" => Stage.context z H T
local notation "G" => Prod.fst (Wire.splitTape p H)
local notation "b₀" => Stage.blank p
local notation "J" => Coherent.Space p w q k l
local notation "F" => Word (Pins.Code p w u q)
local notation "D" => Val (addressWidth p) → Bool
local notation "M" => 2*(q+q)+2
local notation "K" => Stack p w u q k l
local notation "P" => Hardware p w u q k l
local notation "dec" => Pulse.Payload.decode (p:=p) (w:=w) (u:=u) (4*q)

def operand {w : ℕ} : Pulse.Output p w u → Fin u × Source.Cipher p
  | some (.select i ct,_) => (i,ct)
  | _ => (0,z.1.body (0,0),z.1.salt (0,0))

def bankRows (p : Profile) (w u q k l : ℕ) (s : Stack p w u q k l) :=
  SynthScan.board p w q k l s.2.2

local notation "rs" => bankRows p w u q k l

def checks :=
  let arg (s : K) := operand (w:=w) z (dec s.1)
  SynthScan.flags z.1.keys z.2 (fun _ => G ∘ z.1.keys)
    (fun s => (arg s).1) (fun s => (arg s).2.1) (fun s => (arg s).2.2) rs

def probe : Shared.Circuit p P :=
  let arg (s : K) := operand (w:=w) z (dec s.1)
  SynthScan.probe cx z.1.keys z.2 (fun _ => G ∘ z.1.keys)
    (fun s => (arg s).1) (fun s => (arg s).2.1) (fun s => (arg s).2.2) rs

def liveFlags (v : F) (b : QROM.Word (rowBits p)) (x : Label p w d) :=
  (SynthScan.idle p,SynthScan.hit (SynthScan.seeds rs) (checks w q k l coin z) T
    (v,b,(E).label x))

local notation "traceAt" => liveFlags cx w q k l le coin T z

include ok in
theorem preserved (v : F) (b : QROM.Word (rowBits p)) (x : Label p w d) :
    traceAt v b (update w coin T z (dec v) x) = traceAt v b x := by
  have same : SynthScan.board p w q k l ((E).label (update w coin T z (dec v) x)) =
      SynthScan.board p w q k l ((E).label x) := by
    funext i
    exact (SynthScan.board_label cx ok w q k l le _ i).trans (by
      rw [unchanged]
      exact (SynthScan.board_label cx ok w q k l le x i).symm)
  unfold liveFlags
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [SynthScan.hit,checks,SynthScan.flags,SynthScan.seeds,bankRows,same]

def chosen {w : ℕ} (o : Pulse.Output p w u) (x : Label p w d) : Option (Derive p) :=
  let a := operand z o
  Transport.select V a.1 a.2.1 a.2.2 (Control.visible _ _ d x).2

theorem stable (o : Pulse.Output p w u) (x : Label p w d) :
    chosen coin T z o (update w coin T z o x) = chosen coin T z o x := by
  unfold chosen
  rw [unchanged]

include ok in
theorem probe_at (ψ : State P) (v : F) (b : QROM.Word (rowBits p)) (dst : D)
    (x : Label p w d) (hx : Physical.cost p w d x ≤ B) :
    (probe cx w q k l coin z).run T ψ (traceAt v b x,dst,v,b,(E).label x) =
      ψ (SynthScan.zero p M,(fun i => dst i ^^ value cx.encode (chosen coin T z (dec v) x) i),
        v,b,(E).label x) := by
  let a := fun s : K => operand (w:=w) z (dec s.1)
  let r := fun s : K => SynthScan.board p w q k l s.2.2
  let vis := Control.visible _ _ d x
  exact SynthScan.probe_apply cx z.1.keys z.2 (fun _ => G ∘ z.1.keys)
    (fun s => (a s).1) (fun s => (a s).2.1) (fun s => (a s).2.2)
    r T ψ dst (v,b,(E).label x) V rfl (fun _ _ => rfl)
    vis.2.1 vis.2.2 (Nat.le.step hx) (SynthScan.board_label cx ok w q k l le x)

def put (dst : D) : Pulse.Output p w u → Unitary J
  | some (.select _ _,j) =>
    let a := Packed.unselect (p:=p) (BitRecord.Select.resultBits dst)
    ((SynthField.selectionPlan p w q k hk le j a).circuit l).run (dummy p)
  | _ => LinearIsometryEquiv.refl ℂ _

include ok in
theorem put_at (ψ : State J) (o : Pulse.Output p w u) (x : Label p w d) :
    put w q k l le hk (value cx.encode (chosen coin T z o x)) o ψ ((E).label x) =
      ψ ((E).label (update w coin T z o x)) := by
  rcases o with _|⟨op,j⟩
  · rfl
  cases op with
  | select i ct =>
    rw [put,BitRecord.Select.bridge cx ok]
    unfold BitRecord.selectedBits
    rw [Packed.unselect_ok]
    exact SynthField.selection_at cx w q k l hk le j _ (dummy p) ψ x
      (fun g => Transport.select V i ct.1 ct.2 g.2) rfl
  | _ => rfl

def record : Unitary P :=
  act (fun _ : SynthScan.Scratch p M => act (fun dst : D =>
    Shared.Circuit.Predicate.bundle (rowBits p) (fun v : F => put w q k l le hk dst (dec v))))

def scan : Shared.Circuit p P :=
  let a := probe cx w q k l coin z
  .seq a (.seq (.fixed (record (u:=u) w q k l le hk)) (.inverse a))

def cleared (p : Profile) (q : ℕ) {X : Type} (x : X) :
    SynthScan.Work p (2*(q+q)+2) (addressWidth p) X :=
  (SynthScan.zero p (2*(q+q)+2),fun _ => false,x)

include ok in
theorem scan_at (ψ : State P) (v : F) (b : QROM.Word (rowBits p))
    (x : Label p w d) (hx : Physical.cost p w d x ≤ B) :
    (scan cx w q k l le coin z hk).run T ψ (cleared p q (v,b,(E).label x)) =
      ψ (cleared p q (v,b,(E).label (update w coin T z (dec v) x))) := by
  let A := (probe cx w q k l coin z).run T
  let pick := value cx.encode (chosen coin T z (dec v) x)
  have inv (φ : State P) : A.symm φ (cleared p q (v,b,(E).label x)) =
      φ (traceAt v b x,pick,v,b,(E).label x) := by
    have he := probe_at cx w q k l le coin T z ok (A.symm φ) v b pick x hx
    change A (A.symm φ) _ = _ at he
    rw [LinearIsometryEquiv.apply_symm_apply] at he
    simp only [pick,Bool.xor_self] at he
    exact he.symm
  change A.symm (record w q k l le hk (A ψ)) (cleared p q (v,b,(E).label x)) = _
  rw [inv]
  let φ : State J := WithLp.toLp 2 fun y => A ψ (traceAt v b x,pick,v,b,y)
  change put w q k l le hk pick (dec v) φ ((E).label x) = _
  rw [put_at cx w q k l le coin T z ok hk]
  let y := update w coin T z (dec v) x
  change (probe cx w q k l coin z).run T ψ (traceAt v b x,pick,v,b,(E).label y) = _
  rw [← preserved cx w q k l le coin T z ok v b x]
  rw [probe_at cx w q k l le coin T z ok _ _ _ _ y ((update_cost _ _ _ _ _ _).le.trans hx)]
  simp only [y,stable,pick,Bool.xor_self]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
