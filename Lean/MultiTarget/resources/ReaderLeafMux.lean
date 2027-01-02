import ReaderLeafWrite
import ReaderLeafSelect
import ReaderStoreCompare

/-! A save is a finite multiplexer whose tests and bodies have
varying sizes. The lower-level padded circuit is then injected into
the larger work bank. The injection preserves all three offsets. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {u c w q k m d : ℕ} {U C W : ℕ → ℕ}
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem map_extend (le : w+1 ≤ m+1) (xs : List (Local (Header p) (w+1))) :
    (xs.map (Placement.wire (Stage.extendLE le))).map fields = xs.map fields := by
  induction xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,ih]
    cases g <;> rfl

abbrev small (p : Profile) (w q : ℕ) :=
  MatrixOracle.slots p+innerWidth p w q (Store.minimum p w q)

abbrev padded (p : Profile) (w q : ℕ) :=
  (small p w q+1)+1+((small p w q+1)+2)

private def testsFor (w q k : ℕ) (v : Store.Payload p) (le : Store.extraBits p q ≤ k) :
    Pad p (MatrixOracle.slots p + innerWidth p w q k + 1) :=
  Store.compare v w q k le

def compareAt (p : Profile) [LinearOrder (Derive p)] (w q : ℕ) (v : Store.Payload p) :=
  testsFor w q (Store.minimum p w q) v (Saved.room_min p w q)

private def putFor (w q k i : ℕ) (v : Leaf.History.Value p)
    (le : Physical.entryWidth p w + 3 ≤ k) :
    List (Local (Header p) (MatrixOracle.slots p + innerWidth p w q k + 1)) :=
  (Stage.constantCode (w:=w) (k:=k) q i le (Leaf.History.Value.entry w v)).val

def putAt (w q i : ℕ) (v : Leaf.History.Value p) :=
  putFor w q (Store.minimum p w q) i v (Nat.le_add_right _ _)

private def combine {n : ℕ} (test : Store.Payload p → Pad p (n+1))
    (body : Store.Payload p → List (Local (Header p) (n+1)))
    (vs : List (Store.Payload p)) :
    List (Local (Header p) ((n+1)+1+((n+1)+2)+1)) := circuit test body vs

def arms (w q i : ℕ) (values : Store.Payload p → Leaf.History.Value p)
    (vs : List (Store.Payload p)) :=
  combine (n:=small p w q) (compareAt p w q) (fun v => putAt w q i (values v)) vs

private theorem combine_cons {n : ℕ} (test : Store.Payload p → Pad p (n+1))
    (body : Store.Payload p → List (Local (Header p) (n+1)))
    (v : Store.Payload p) (vs : List (Store.Payload p)) :
    (guarded (test v) (body v)).map (fields (w:=(n+1)+1+((n+1)+2))) ++
      (combine test body vs).map (fields (w:=(n+1)+1+((n+1)+2))) =
    (combine test body (v::vs)).map (fields (w:=(n+1)+1+((n+1)+2))) := by
  unfold combine circuit
  rw [List.flatMap_cons,List.map_append]

private theorem grow_min {t : ℕ}
    (hk : t + (rawWidth p w q t + 4) ≤ k) (i : ℕ)
    (mem : Physical.entryWidth p w + 3 ≤ t) (cmp : Store.extraBits p q ≤ t)
    (values : Store.Payload p → Leaf.History.Value p) :
    let N := MatrixOracle.slots p + innerWidth p w q t
    (combine (n:=N) (fun v => testsFor w q t v cmp)
      (fun v => putFor w q t i (values v) mem) Finset.univ.toList).map
      (fields (w:=(N+1)+1+((N+1)+2))) =
    (Stage.growCode hk (Store.saved q i (fun v => Leaf.History.Value.entry w (values v))
      mem cmp).val).val.map (fields (w:=MatrixOracle.slots p + innerWidth p w q k)) := by
  intro N
  have le : (N+1)+1+((N+1)+2)+1 ≤ MatrixOracle.slots p + innerWidth p w q k + 1 := by
    unfold rawWidth innerWidth Physical.extra at hk
    unfold N innerWidth Physical.extra
    omega
  exact (map_extend le (combine (n:=N) (fun v => testsFor w q t v cmp)
    (fun v => putFor w q t i (values v) mem) Finset.univ.toList)).symm

theorem grown_eq (hk : Store.need p w q ≤ k) (i : ℕ)
    (values : Store.Payload p → Leaf.History.Value p)
    (f : Store.Payload p → Physical.Entry p w)
    (ok : ∀ v, Leaf.History.Value.entry w (values v) = f v) :
    (arms w q i values Finset.univ.toList).map (fields (w:=padded p w q)) =
      (Store.grown i f hk).val.map (fields (w:=MatrixOracle.slots p + innerWidth p w q k)) := by
  have h : f = fun v => Leaf.History.Value.entry w (values v) := funext (fun v => (ok v).symm)
  rw [h]
  exact grow_min (w:=w) (q:=q) (t:=Store.minimum p w q) hk i (Nat.le_add_right _ _)
    (Saved.room_min p w q) values

variable (a : Source.Family p U W) (sz : Sizes U C)
  [∀ n, NeZero (U n)] [∀ n, NeZero (C n)]

def record (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :=
  ((branch a n x r).map Prod.snd).getD 0

def body (v : Store.Payload p) (n : ℕ) (x : Packet p (U n) (C n)) (r : List ℕ) :=
  putAt (W n) (a.uniform.time n) (record a n x r) (Leaf.stored x (branch a n x r) v)

def bodyReader (v : Store.Payload p) :
    Indexed (packetInput p U C true) 1 (missing p) (fun n x r =>
      (body a v n x r).map (fields (w:=small p (W n) (a.uniform.time n)))) := by
  let read := Leaf.storedAt a sz v
  refine (Leaf.History.writeReader (v:=fun n x r _ => Leaf.stored x (branch a n x r) v)
    (workReader a) (clockReader a) (recordReader a sz) (Counter.const 0) (fun _ => read)).congr ?_
  intro n x r _
  exact (Leaf.History.writing_eq (p:=p) (w:=W n) (q:=a.uniform.time n)
    (k:=Store.minimum p (W n) (a.uniform.time n)) (record a n x r)
    (Nat.le_add_right _ _) 0 (fun _ => Leaf.stored x (branch a n x r) v)).symm

private def encoded {n : ℕ} (gs : Pad p (n+1)) :=
  gs.map (fields (w:=(n+1)+1+((n+1)+2)))

private theorem test_fields (w q k : ℕ) (v : Store.Payload p) (le : Store.extraBits p q ≤ k) :
    let N := MatrixOracle.slots p + innerWidth p w q k
    Saved.compareFields v w q k le =
      encoded (n:=N) (testsFor w q k v le) := rfl

private theorem cap_width (p : Profile) (w q k : ℕ) :
    rawWidth p w q k = MatrixOracle.slots p + innerWidth p w q k + 1 := rfl

private def readWidth : Counter (packetInput p U C true) 1
    (fun n _ _ => small p (W n) (a.uniform.time n)+1) :=
  (storeWidth (workReader a) (clockReader a) p).congr (fun n _ _ _ =>
    cap_width p (W n) (a.uniform.time n) (Store.minimum p (W n) (a.uniform.time n)))

private def testReaderAt (v : Store.Payload p) :
    Indexed (packetInput p U C true) 1 (missing p) (fun n _ _ =>
      encoded (n:=small p (W n) (a.uniform.time n)) (compareAt p (W n) (a.uniform.time n) v)) :=
  (storeCompare (workReader a) (clockReader a) v).congr (fun n _ _ _ =>
    test_fields (W n) (a.uniform.time n) (Store.minimum p (W n) (a.uniform.time n)) v
      (Saved.room_min p (W n) (a.uniform.time n)))

private def collect {X : ℕ → Type} {input : ∀ n, X n → Streaming.Box.Bits}
    (f : ℕ → ℕ) (width : Counter input 1 (fun n _ _ => f n+1))
    (tests : ∀ n, Store.Payload p → Pad p (f n+1))
    (bodies : ∀ n, X n → List ℕ → Store.Payload p → List (Local (Header p) (f n+1)))
    (checkAt : ∀ v, Indexed input 1 (missing p) (fun n _ _ => encoded (n:=f n) (tests n v)))
    (runAt : ∀ v, Indexed input 1 (missing p) (fun n x r => (bodies n x r v).map fields))
    (vs : List (Store.Payload p)) :
    Indexed input 1 (missing p) (fun n x r =>
      (combine (tests n) (bodies n x r) vs).map (fields (w:=(f n+1)+1+((f n+1)+2)))) := by
  induction vs with
  | nil => exact Indexed.nil
  | cons v vs ih =>
    let g := replay (f:=f) (tests:=fun n _ _ => tests n v)
      (body:=fun n x r => bodies n x r v) width (checkAt v) (runAt v)
    exact (g.append ih).congr (fun n x r _ => combine_cons (tests n) (bodies n x r) v vs)

def allReader (vs : List (Store.Payload p)) :
    Indexed (packetInput p U C true) 1 (missing p) (fun n x r =>
      (arms (W n) (a.uniform.time n) (record a n x r) (Leaf.stored x (branch a n x r)) vs).map
        (fields (w:=padded p (W n) (a.uniform.time n)))) :=
  collect (fun n => small p (W n) (a.uniform.time n)) (readWidth a)
    (fun n => compareAt p (W n) (a.uniform.time n))
    (fun n x r v => body a v n x r) (testReaderAt a) (bodyReader a sz) vs

def isSave : Pulse.Output p w u → Bool
  | some (.select _ _,_) | some (.saveReply,_) => true
  | _ => false

def saveTest : Read (packetInput p U C true) 1 (fun n x r => isSave (branch a n x r)) :=
  let dec := operandReaders a sz
  ((dec.select.pair dec.save).map (fun b => b.1.isSome || b.2)).congr (by
    intro n x r _
    unfold args
    rcases branch a n x r with _|⟨g,i⟩
    · rfl
    · cases g <;> rfl)

def saveReader :
    Indexed (packetInput p U C true) 1 (missing p) (fun n x r =>
      if isSave (branch a n x r) then (leaf a sz n x r).map fields else []) := by
  refine (Indexed.choose (saveTest a sz) (allReader a sz Finset.univ.toList) Indexed.nil).congr ?_
  intro n x r _
  unfold record branch leaf
  rcases chooseAt p (W n) (U n) (a.uniform.time n) (atReg 0 r) with _|⟨g,i⟩
  · rfl
  · cases g with
    | select j ct =>
      exact grown_eq (storeFits a sz n) i.val
        (Leaf.stored x (w:=W n) (some (.select j ct,i.val))) (Store.selectValue x j ct (W n))
        (fun v => Leaf.select_eq x j ct v i.val)
    | saveReply =>
      exact grown_eq (storeFits a sz n) i.val
        (Leaf.stored x (w:=W n) (some (.saveReply,i.val))) (fun v => Sum.inr v.2.1) (fun _ => rfl)
    | _ => rfl

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Dynamic
