import AddressParseCostErase

/-! Expand the parser's bill by field. Each printed payload bit receives
two visits in the framed input, for its prefix and value. Every block,
including an empty block, contributes one terminator. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}
namespace Paid

/-- Fields in the order consumed by the line decoder. All unary
indices have a final zero. The legacy record scan is separate. -/
def fields : Instr p (w+1) → List ℕ
  | .queryT | .queryH => [2]
  | .legacy a => [2,(old a).length+1,(old a).length]
  | .read (.inl j) i | .write i (.inl j) => [3,1,j.val+1,i.val+1]
  | .read (.inr j) i | .write i (.inr j) => [3,1,j.val+1,i.val+1]

theorem fields_eq (a : Instr p (w+1)) : (fields a).sum = (line a).length := by
  cases a with
  | queryT | queryH => rfl
  | legacy a => simp [fields,line,natBits];omega
  | read j i | write i j =>
    cases j <;> simp [fields,line,pinBits,natBits] <;> omega

variable (b t : ℕ)

def lineFee (a : Instr p (w+1)) :=
  ((fields a).map (fun n => n*(2*b))).sum + records a*t

def blockFee (xs : List (Instr p (w+1))) := (xs.map (lineFee b t)).sum + b

def probeFee (a : Probe p w) :=
  blockFee b t a.before + blockFee b t a.test + blockFee b t a.oracle

/-- The two leading unary fields, all blocks, and the end marker. -/
def fee (l : Listing p w) :=
  (l.probes.length+1)*b + (l.signal.val+1)*b + blockFee b t l.boot +
    (l.probes.map (probeFee b t)).sum + blockFee b t l.tail + b

theorem lineFee_eq (a : Instr p (w+1)) :
    lineFee b t a = (line a).length*(2*b) + records a*t := by
  rw [lineFee,← fields_eq]
  have scale (xs : List ℕ) : (xs.map (fun n => n*(2*b))).sum = xs.sum*(2*b) := by
    induction xs <;> simp_all [Nat.add_mul]
  rw [scale]

theorem blockFee_eq (xs : List (Instr p (w+1))) :
    blockFee b t xs = (encode xs).length*(2*b) + count xs*t + b := by
  induction xs with
  | nil => simp [blockFee,count,encode]
  | cons a xs ih =>
    unfold blockFee at ih ⊢
    rw [List.map_cons,List.sum_cons,lineFee_eq,add_assoc,ih,
      show count (a::xs) = records a + count xs by simp [count],
      show encode (a::xs) = line a ++ encode xs from List.flatMap_cons,List.length_append]
    ring

theorem probesFee_eq (cs : List (Probe p w)) :
    (cs.map (probeFee b t)).sum =
      (cs.map probePayload).sum*(2*b) + (cs.map part).sum*t + 3*cs.length*b := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [probeFee,blockFee_eq,part,probePayload,List.map_cons,List.sum_cons,List.length_cons]
    ring

theorem fee_eq (l : Listing p w) :
    fee b t l = ((emit l).length+1)*b + total l*t := by
  rw [fee,probesFee_eq,blockFee_eq,blockFee_eq,emit_length]
  unfold total payload
  ring

def fieldsBill (l : Listing p w) (g : ℕ) : Bill where
  time := fee (12*slot p w g) (MatrixOracle.Demand.Binary.price p w g) l
  space := fee (4*slot p w g) (slot p w g) l

theorem fields_run (l : Listing p w) (g : ℕ) (h : (emit l).length ≤ g) :
    read p w g (emit l) = some (l,fieldsBill l g) ∧
    (fieldsBill l g).time ≤ time p w g ∧ (fieldsBill l g).space ≤ space p w g := by
  have e : fieldsBill l g = bill p w g (emit l).length (total l) := by
    simp only [fieldsBill,bill,fee_eq]
  rw [e]
  exact ⟨read_emit l g,bound l g h⟩

end Paid
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
