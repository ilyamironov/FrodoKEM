import RouteReadStage
import RouteEmbed

/-! Pull the packed query back to the measured lane. The coefficient
at a reachable output depends only on one more occupied cell. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumSparseStorage.SlotGates QuantumSparseHadamard
open Frodo.KEM (Profile)
open PrivateCoins Rewind Assembly QuantumChallengeCell
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a q : ℕ}

open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open QuantumSparseStorage (encode asTable sparseRead encode_update split_workspace SparseKet)
open Figure5MeasuredCompiler (compressedRead_sum)
open SparseDB (weight Within)
open Source (Wires)
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "D" => DB (Derive p) (Seed p)
local notation "I" => Wires p w × D
variable (h : Tape p) (T : Table p) (q : ℕ) (cx : Address (Derive p) a)

abbrev bankSize (p : Profile) (q a : ℕ) := Route.wiresUsed q a (8*p.seedSEBytes)
abbrev Tail (p : Profile) (w : ℕ) := Figure5QuantumCPA.Addr p × Bits (w+1)

theorem cells (u : State I) (v : State (V p × D)) (x : Wires p w) (d : D)
    (hd : weight (x,d) ≤ q+1)
    (agree : ∀ y r, retain y = retain x → weight (y,r) ≤ q+2 → v (stage y,r) = u (y,r)) :
    Frame.gRead (targetPort h) v (stage x,d) = Frame.gRead (sourcePort h w) u (x,d) := by
  rw [Frame.gRead_apply,Frame.gRead_apply,compressedRead_sum,compressedRead_sum]
  let P := sourcePort h w
  have addr : (targetPort h).address (stage x) = P.address x := rfl
  dsimp only
  rw [addr]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [← move]
  refine agree _ _ (stays h i x) ?_
  unfold SparseDB.weight
  dsimp only
  rw [encode_update]
  exact (split_workspace ..).trans (Nat.succ_le_succ hd)

variable {n : ℕ} (f : Fin (bankSize p q a) ↪ Fin n) (r : Tail p w → Bits n)
def placed (x : I) : Register p n :=
  Placement.put f (r (retain x.1))
    (Route.live q (tag p) cx (coding p) (stage x.1) (encode x.2))

def ops (f : Fin (bankSize p q a) ↪ Fin n) :=
  Placement.lift f (Route.query p q a (8*p.seedSEBytes))

theorem local_read (u : State I) (t : State (Register p n))
    (agree : ∀ y, weight y ≤ q+2 → t (placed q cx f r y) = u y)
    (x : Wires p w) (d : D) (hd : weight (x,d) ≤ q+1) :
    gate h T (block (ops (p:=p) (q:=q) (a:=a) f)) t (placed q cx f r (x,d)) =
    Frame.gRead (sourcePort h w) u (x,d) := by
  let z := r (retain x)
  let s : State (Register p (bankSize p q a)) := WithLp.toLp 2 fun i => t (Placement.put f z i)
  let v : SparseKet (Derive p) (Seed p) (V p) :=
    WithLp.toLp 2 fun i => s (Route.live q (tag p) cx (coding p) i.1 i.2)
  have ok := Placement.along h T f z (Route.query p q a (8*p.seedSEBytes)) s t (fun _ => rfl)
    (Route.live q (tag p) cx (coding p) (stage x) (encode d))
  refine ok.trans ?_
  refine (Route.query_ok h T q (tag p) cx (coding p) s v (fun _ _ _ => rfl)
    (stage x) (encode d) hd).trans ?_
  change asTable (sparseRead (targetPort h) v) (stage x,d) = _
  rw [SparseDB.read_eq]
  apply cells h q u _ x d hd
  intro y b hs hb
  rw [←agree _ hb]
  unfold placed
  dsimp only
  rw [hs]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
