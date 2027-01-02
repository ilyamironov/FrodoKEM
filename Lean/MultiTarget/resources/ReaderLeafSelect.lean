import ReaderLeafDispatch
import ReaderLeafPatterns
import ReaderOwner

/-! For selection, the finite data of a request consist of a digest,
a ciphertext and the encryption function on the fixed digest space.
Each entry of that function is read via the actual first-owner rule.
No assumption is made about uniqueness of public keys or digests. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {u c w q k d : ℕ} {U C W : ℕ → ℕ}

def tabulate {A B : Type} [Fintype A] [Fintype B] {X : ℕ → Type}
    {input : ∀ n, X n → Streaming.Box.Bits} (f : ∀ n, X n → List ℕ → A → B)
    (cells : ∀ i, Read input d (fun n x r => f n x r i)) : Read input d f :=
  let e := Fintype.equivFin A
  let t := gather (Fintype.card A) (fun n x r i => f n x r (e.symm i)) (fun i => cells (e.symm i))
  (t.map fun g => g ∘ e).congr (by intros;funext i;simp)

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

def result (v : Store.Payload p) (enc : Field p → Field p → Seed p → Body p)
    (key : Pub p) (ct : Option (Source.Cipher p)) (save : Bool) : History.Value p :=
  if save then .reply v.2.1 else
  match ct with
  | none => .select none
  | some t =>
    let g := (splitTape p (Routed.Joint.env p v.1).1).1
    .select (QuantumExtract.extraction (GHS5.fibers enc (g key) t.1 t.2) v.2.2)

def stored [NeZero u] (z : Packet p u c) (op : Pulse.Output p w u) (v : Store.Payload p) :=
  let g := (splitTape p (Routed.Joint.env p v.1).1).1
  let enc := MatrixOracle.reencrypt z.2 z.1.keys g (Routed.Joint.env p v.1).2
  let ar := operands (op.map Prod.fst)
  result v enc (z.1.keys (index0 u (selUser ar))) ((selectOp ar).map Sigma.snd)
    (saveOp ar).isSome

theorem select_eq [NeZero u] (z : Packet p u c) (i : Fin u) (ct : Source.Cipher p)
    (v : Store.Payload p) (r : ℕ) :
    History.Value.entry w (stored z (w:=w) (some (.select i ct,r)) v) =
      Store.selectValue z i ct w v := by
  unfold stored
  dsimp only
  change History.Value.entry w (result v _ (z.1.keys (index0 u i.val)) (some ct) false) = _
  rw [index0_val]
  rfl

variable [∀ n, NeZero (U n)] (a : Source.Family p U W) (sz : Sizes U C)

def storedAt (v : Store.Payload p) :
    Read (packetInput p U C true) 1 (fun n x r => stored x (Dynamic.branch a n x r) v) :=
  let g := (splitTape p (Routed.Joint.env p v.1).1).1
  let t := (Routed.Joint.env p v.1).2
  let dec := Dynamic.operandReaders a sz
  let enc := tabulate (input:=packetInput p U C true) (d:=1)
    (fun _ x _ => MatrixOracle.reencrypt x.2 x.1.keys g t) (fun h => encryptionAt sz g h t)
  (enc.pair ((keyAt dec.selected sz).pair (dec.select.pair dec.save))).map
    (fun x => result v x.1 x.2.1 x.2.2.1 x.2.2.2)

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
