import MatPhysicalCost
import MatRowAddress
import MatHeaderPulse

/-! # Size of the printed two-level listing

Only boot and the two data operations in each cell require
factorization. Header tests enumerate candidate labels. We bound
their lengths separately, before the forward and reverse sweeps.
The register width includes the cache of matrices and the optional
hit index shared by the two sweeps. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
open Frodo Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Fetch
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n w q : ℕ}

/-- One capture per bank bit and one eight-instruction wrapper per address. -/
def bootBound (p : Profile) (a : ℕ) :=
  a + Fintype.card (RowID p) * 8

variable (e : Fin a ≃ Fetch.Location p)

private theorem batch_length (w : ℕ) (r : RowID p) :
    (batch e w r).length =
      (∑ i ∈ destinations e r, (sampleBit e w i).length) + 8 := by
  simp only [batch,batchAt,ask,samples,List.length_append,List.length_cons,List.length_nil,
    List.length_flatMap,List.map_reverse,List.sum_reverse,Finset.sum_map_toList]
  omega

theorem boot_length (w : ℕ) :
    (boot e w).length =
      (∑ i : Fin a, (sampleBit e w i).length) + Fintype.card (RowID p) * 8 := by
  rw [boot,gather,List.length_flatMap,List.map_reverse,List.sum_reverse,Finset.sum_map_toList]
  simp_rw [batch_length]
  rw [Finset.sum_add_distrib,sum_destinations,Finset.sum_const,Finset.card_univ,smul_eq_mul]

/-- The per-bit capture lists have exactly the same total length. Only the
two queries and six setup/cleanup instructions are shared within a row. -/
theorem bitwise_length (w : ℕ) :
    (∑ i : Fin a, (copy (Fin.natAdd a (0 : Fin (w+1)))
      (Fin.castAdd (w+1) i) (e i)).length) + Fintype.card (RowID p) * 8 =
      (boot e w).length + a * 8 := by
  have step (i : Fin a) :
      (copy (Fin.natAdd a (0 : Fin (w+1))) (Fin.castAdd (w+1) i) (e i)).length =
      (sampleBit e w i).length + 8 := by
    unfold sampleBit
    rcases e i with ⟨x,j⟩ | ⟨x,j⟩ <;>
      simp only [copy,Fetch.run,ask,lane,List.length_append,List.length_cons,List.length_nil] <;>
      omega
  simp_rw [step]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    boot_length,Nat.add_right_comm]

theorem boot_exact (w : ℕ) :
    (boot e w).length = a + 8 * Fintype.card (RowID p) := by
  rw [boot_length]
  simp [sampleBit,capture,Nat.mul_comm]

theorem boot_size (w : ℕ) : (boot e w).length ≤ bootBound p a := by
  rw [boot_exact,bootBound,Nat.mul_comm 8]

private theorem resize_size (n b : ℕ) (hn : n = a+b+1) :
    (resize e n b hn).length ≤ bootBound p a := by
  subst n
  exact boot_size e b

def testBound (p : Profile) (a w : ℕ) :=
  (4*(a+(w+1))+3) * dimension p (a+(w+1))

private theorem inspect_size (E : Loader.Mem p → Finset (Register p (w+1))) :
    (inspect (w:=w) e E).length ≤ testBound p a w := by
  unfold inspect
  exact (Detect.detector_bound _).trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))

private theorem ops_size (U : Loader.Mem p → Unitary (Register p (w+1))) :
    (split (ops e U)).length ≤ factor p (dim a w) := by
  have h := split_length (ops e U)
  rw [show (ops e U).length = 1 from rfl,Nat.one_mul] at h
  exact h

private theorem prepend (xs : List (Op p n)) (ys : List (Instruction p n)) :
    (split (xs.map Instruction.plain ++ ys)).length = xs.length + (split ys).length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons i xs ih =>
    change (Atom.plain i :: split (xs.map Instruction.plain ++ ys)).length = _
    rw [List.length_cons,List.length_cons,ih,Nat.succ_add]

def listingBound (p : Profile) (a w q : ℕ) :=
  let d := factor p (dim a w)
  let r := testBound p a w
  bootBound p a + d + q*(d+r+d) + r

theorem listing_size (V : Loader.Mem p → LocalPlan (Register p (w+1)) q) :
    (expand (listing (w:=w) e V)).size ≤ listingBound p a w q := by
  simp only [SplitListing.size,expand,splitPiece,listing,piece,listingBound,prepend]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ (ops_size ..)) ?_) (inspect_size ..)
  · unfold beginOps
    exact resize_size ..
  · refine (Finset.sum_le_sum (fun i _ =>
      Nat.add_le_add (Nat.add_le_add (ops_size e (fun d => ((V d).cells i).before))
        (inspect_size e (fun d => ((V d).cells i).ready)))
          (ops_size e (fun d => ((V d).cells i).oracle)))).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,le_refl]

theorem cache_bits (p : Profile) (u n t : ℕ) :
    Storage.bits ((Fin u → Matrix p) × Assembly.Joint t (Register p n)) ≤
      u*(p.n*(p.n*p.d)) + (Nat.clog 2 (2*t+2) + (portWidth p + n)) := by
  have left := (Storage.encoding _ _).mp ⟨(encodeCache p u).toEmbedding⟩
  have right := (Assembly.joint_bits t (Register p n)).trans
    (Nat.add_le_add_left (UniformGate.width p _) _)
  apply Nat.clog_le_of_le_pow
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul (Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mp left)
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mp right)

theorem listing_bits (p : Profile) (u a w t : ℕ) :
    Storage.bits ((Fin u → Matrix p) × Assembly.Joint t (Register p (dim a w))) ≤
      u*(p.n*(p.n*p.d)) + (Nat.clog 2 (2*t+2) + (portWidth p + dim a w)) :=
  cache_bits p u (dim a w) t

theorem machine_bits (p : Profile) (u a w t : ℕ) :
    Storage.bits (Port.Addr p × (Fin u → Matrix p) ×
      Assembly.Joint t (Register p (TwoLevel.Pulse.width (dim a w)))) ≤
      addressBits p + (u*(p.n*(p.n*p.d)) +
        (Nat.clog 2 (2*t+2) + (portWidth p + TwoLevel.Pulse.width (dim a w)))) := by
  apply Nat.clog_le_of_le_pow
  rw [Fintype.card_prod,pow_add]
  have addr : Fintype.card (Port.Addr p) = 2 ^ addressBits p := by
    simp [Port.Addr,QROM.Word]
  rw [addr]
  exact Nat.mul_le_mul_left _
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (cache_bits p u _ t))

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
