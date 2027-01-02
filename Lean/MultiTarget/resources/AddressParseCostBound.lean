import AddressParseCost

/-! Sequential slot accounting in the same model as UniformClock and
BitParser. Count the actual printed bits (with one end marker) and the
actual number of decoded legacy tokens. The latter have a separate
charge for the complete token reader, including canonical comparison,
mask selection, cursor updates and the reverse traversal. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}
namespace Paid
open MatrixOracle.Demand.Binary (stride price price_le)

/-- The charge for legacy fields is the sum of the real ingest bill and
the fixed scans of the token decoder. -/
theorem legacy_run (a : Op p (w+1)) (g : ℕ) :
    let ts := Assembler.instruction a
    let r := ingest g ts ({} : Reader p w)
    MatrixOracle.Demand.Binary.scan p (old a).length (old a) = some ts ∧
    r.1.boot.head? = some a ∧
    r.2 + ts.length*(12*stride p+23*23) = ts.length*price p w g := by
  dsimp only
  refine ⟨MatrixOracle.Demand.Binary.scan_encoded _
    _ (MatrixOracle.Demand.Binary.enough _ le_rfl),?_⟩
  rw [ingest_exact,Assembler.read_instruction]
  refine ⟨rfl,?_⟩
  unfold price
  ring

theorem records_le (a : Instr p (w+1)) :
    records a * stride p ≤ (line a).length := by
  cases a with
  | legacy a => rw [legacy_length,records,stride]; omega
  | _ => simp [records]

theorem count_le (xs : List (Instr p (w+1))) :
    count xs * stride p ≤ (encode xs).length := by
  induction xs with
  | nil => simp [count,encode]
  | cons a xs ih =>
    rw [show count (a::xs) = records a + count xs by simp [count],
      Nat.add_mul,show encode (a::xs) = line a ++ encode xs from List.flatMap_cons,
      List.length_append]
    exact Nat.add_le_add (records_le a) ih

theorem parts_le (cs : List (Probe p w)) :
    (cs.map part).sum * stride p ≤ (cs.map probePayload).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,part,probePayload,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (count_le c.before) (count_le c.test)) (count_le c.oracle)) ih

theorem total_le (l : Listing p w) : total l * stride p ≤ payload l := by
  simp only [total,payload,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (count_le l.boot) (parts_le l.probes)) (count_le l.tail)

structure Bill where
  time : ℕ
  space : ℕ

/-- Four slots per printed bit and end marker, for input, unframing,
cursor/continuation and output. Charge three slot traversals of each
bank for reads, updates and copies. This also covers scans of block
lengths, take/drop and unary bound checks. Legacy tokens have their
own slot and decoder bill. The estimate discards no temporary storage. -/
def bill (p : Profile) (w g n k : ℕ) : Bill where
  time := (n+1)*(12*slot p w g) + k*price p w g
  space := (n+1)*(4*slot p w g) + k*slot p w g

def read (p : Profile) (w g : ℕ) (raw : List Bool) : Option (Listing p w × Bill) :=
  (front p w g raw).map fun r => (r.1,bill p w g raw.length r.2)

@[simp] theorem read_emit (l : Listing p w) (g : ℕ) :
    read p w g (emit l) = some (l,bill p w g (emit l).length (total l)) := by
  simp [read]

def time (p : Profile) (w g : ℕ) := (g+1)*(16*slot p w g)
def space (p : Profile) (w g : ℕ) := (g+1)*(5*slot p w g)

theorem bound (l : Listing p w) (g : ℕ) (h : (emit l).length ≤ g) :
    let b := bill p w g (emit l).length (total l)
    b.time ≤ time p w g ∧ b.space ≤ space p w g := by
  have ht : total l * stride p ≤ g+1 := by
    have := total_le l
    rw [emit_length] at h
    omega
  have hn := (Nat.le_mul_of_pos_right (total l) (show 0 < stride p by unfold stride;omega)).trans ht
  have hc : total l * price p w g ≤ (g+1)*(4*slot p w g) := by
    refine (Nat.mul_le_mul_left _ (price_le p w g)).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  dsimp only [bill,time,space]
  constructor
  · refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)) hc).trans ?_
    exact le_of_eq (by ring)
  · refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1))
      (Nat.mul_le_mul_right _ hn)).trans ?_
    exact le_of_eq (by ring)

theorem run (l : Listing p w) (g : ℕ) (h : (emit l).length ≤ g) :
    ∃ b, read p w g (emit l) = some (l,b) ∧ b.time ≤ time p w g ∧ b.space ≤ space p w g :=
  ⟨_,read_emit l g,bound l g h⟩

variable {P : ℕ → Profile} {W G : ℕ → ℕ}

theorem slot_poly (hp : Poly (fun i => portWidth (P i))) (hw : Poly W) (hg : Poly G) :
    Poly (fun i => slot (P i) (W i) (G i)) :=
  ((((Poly.const 23).add ((Poly.const 2).mul hp)).add
    ((Poly.const 3).mul (hw.add (Poly.const 1)))).add (Poly.const 5)).add (hg.add (Poly.const 1))

theorem time_poly (hp : Poly (fun i => portWidth (P i))) (hw : Poly W) (hg : Poly G) :
    Poly (fun i => time (P i) (W i) (G i)) :=
  (hg.add (Poly.const 1)).mul ((Poly.const 16).mul (slot_poly hp hw hg))

theorem space_poly (hp : Poly (fun i => portWidth (P i))) (hw : Poly W) (hg : Poly G) :
    Poly (fun i => space (P i) (W i) (G i)) :=
  (hg.add (Poly.const 1)).mul ((Poly.const 5).mul (slot_poly hp hw hg))

end Paid
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
