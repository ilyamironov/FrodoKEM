import MatJoin
import MatSplitCost

/-! # Exact oracle use by the split physical listing

The loader copies all bits of each row into the answer bank between
two XOR queries. The second query restores the header. The remaining
operations, including the two sweeps and all detectors, use no oracle.
The matrix cache is populated separately. -/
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

def privateReads (p : Profile) := 2 * Fintype.card (Figure5QuantumCPA.Addr p)
def expansionReads (p : Profile) := 2 * Fintype.card (Shared.Address p)

/-- Widths of the two response registers. Each factor is the number
of pairs of queries formerly charged for one address. The shared reply
is tagged and includes both the key and encryption noise slots. -/
theorem row_factors (p : Profile) :
    (p.secBytes*8, rowBits p) =
    match p.level with
    | .l640 => (128, 328705)
    | .l976 => (192, 500737)
    | .l1344 => (256, 689153) := by
  unfold rowBits
  rw [(AdaptiveNoise.slot_counts p.n).1,(AdaptiveNoise.slot_counts p.n).2]
  unfold Profile.secBytes Profile.n Profile.b
  cases p.level <;> rfl

private theorem join_price (xs ys : List (Op p n)) (v x : ℕ) :
    (block (xs ++ ys)).weighted v x 0 =
      (block xs).weighted v x 0 + (block ys).weighted v x 0 := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons op xs ih =>
    rw [List.cons_append,block,block,Program.weighted,Program.weighted,ih,Nat.add_assoc]

private theorem free {A : Type} (f : A → Local (Header p) n) (xs : List A) (v x : ℕ) :
    (block (xs.map (fun i => Op.localGate (f i)))).weighted v x 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact (Nat.zero_add _).trans ih

private theorem ask_price (r : Header p) (c : Fin n) (v x : ℕ) :
    (block (ask r c)).weighted v x 0 = 0 := rfl

private theorem capture_price (i : Fin n) (f : ReplyPin p) (v x : ℕ) :
    (block (capture i f)).weighted v x 0 = 0 := rfl

private def bitPrice (v x : ℕ) : Location p → ℕ
  | .inl _ => x + x
  | .inr _ => v + v

private theorem copy_price (c i : Fin n) (j : Location p) (v x : ℕ) :
    (block (copy c i j)).weighted v x 0 = bitPrice v x j := by
  rcases j with ⟨d,j⟩ | ⟨d,j⟩ <;>
    simp only [copy,Fetch.run,join_price (p:=p) (n:=n),ask_price (p:=p) (n:=n),capture_price (p:=p) (n:=n),Nat.zero_add,Nat.add_zero,
      bitPrice] <;> rfl

private def rowPriceAt (v x : ℕ) : RowID p → ℕ
  | .inl _ => x + x
  | .inr _ => v + v

variable (e : Fin a ≃ Location p)

private theorem samples_price (w : ℕ) (xs : List (Fin a)) (v x : ℕ) :
    (block (samples e w xs)).weighted v x 0 = 0 := by
  rw [samples]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [List.flatMap_cons,join_price,ih,sampleBit,capture_price,Nat.add_zero]

private theorem batch_price (w : ℕ) (r : RowID p) (v x : ℕ) :
    (block (batch e w r)).weighted v x 0 = rowPriceAt v x r := by
  cases r <;>
    simp only [batch,batchAt,join_price (p:=p) (n:=a+(w+1)),ask_price (p:=p) (n:=a+(w+1)),
      samples_price e,Nat.zero_add,Nat.add_zero,rowPriceAt] <;> rfl

private theorem gather_price (w : ℕ) (xs : List (RowID p)) (v x : ℕ) :
    (block (gather e w xs)).weighted v x 0 = (xs.map (rowPriceAt v x)).sum := by
  rw [gather,← List.sum_reverse,← List.map_reverse]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [List.flatMap_cons,join_price,ih,List.map_cons,List.sum_cons,batch_price]

theorem boot_price (w v x : ℕ) :
    (block (boot e w)).weighted v x 0 = privateReads p * v + expansionReads p * x := by
  rw [boot,gather_price,Finset.sum_map_toList,Fintype.sum_sum_type]
  simp only [rowPriceAt,Finset.sum_const,Finset.card_univ,smul_eq_mul,privateReads,expansionReads]
  ring

/-- Comparison with a separate query/unquery pair at every bit offset.
Local gates have price zero on both sides of this comparison. -/
theorem bitwise_price (w v x : ℕ) :
    (∑ i : Fin a, (block (copy (Fin.natAdd a (0 : Fin (w+1)))
      (Fin.castAdd (w+1) i) (e i))).weighted v x 0) =
      (block (boot e w)).weighted ((p.secBytes*8)*v) (rowBits p*x) 0 := by
  simp_rw [copy_price (p:=p) (n:=a+(w+1))]
  rw [boot_price,Equiv.sum_comp e (bitPrice v x),Fintype.sum_sum_type]
  simp only [bitPrice,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,privateReads,expansionReads]
  ring

private theorem resize_price (n b : ℕ) (hn : n = a+b+1) (v x : ℕ) :
    (block (resize e n b hn)).weighted v x 0 = privateReads p * v + expansionReads p * x := by
  subst n
  exact boot_price e b v x

private theorem inspect_price (E : Loader.Mem p → Finset (Register p (w+1))) (v x : ℕ) :
    (block (inspect (a:=a) (w:=w) e E)).weighted v x 0 = 0 := by
  unfold inspect Detect.detector Physical.HeaderGate.physical
  exact free Physical.HeaderGate.Atom.lower _ v x

private theorem boot_ops (xs : List (Op p (dim a w)))
    (U : Loader.Mem p → Unitary (Register p (w+1))) (v x : ℕ) :
    (lower (xs.map Instruction.plain ++ ops e U)).weighted v x 0 =
      (block xs).weighted v x 0 := by
  induction xs with
  | nil => rfl
  | cons g xs ih => exact congrArg (fun t => g.lower.weighted v x 0 + t) ih

private theorem piece_price (s : Fin (dim a w))
    (V : Loader.Mem p → OpCell (Register p (w+1))) (v x : ℕ) :
    (cell s (piece e V)).cost v x 0 = 0 := by
  simp only [Assembly.Cell.cost,cell,piece,inspect_price (w:=w) e,Nat.mul_zero,Nat.add_zero]
  rfl

variable (V : Loader.Mem p → LocalPlan (Register p (w+1)) q)

theorem listing_reads (t v x : ℕ) :
    ((split_script (listing (w:=w) e V)).compile t).program.weighted v x 0 =
      privateReads p * v + expansionReads p * x := by
  rw [script_reads,Assembly.Script.compile_cost]
  simp only [script,listing,boot_ops (w:=w) e,beginOps,resize_price e,inspect_price (w:=w) e,
    List.map_ofFn,Function.comp_def,piece_price (w:=w) e,List.ofFn_const,List.sum_replicate,
    smul_eq_mul,Nat.mul_zero,Nat.add_zero]

theorem listing_calls (t : ℕ) :
    ((split_script (listing (w:=w) e V)).compile t).program.calls = privateReads p := by
  rw [Program.weighted_calls,listing_reads]
  simp

theorem listing_queries (t : ℕ) (h : Tape p) :
    (((split_script (listing (w:=w) e V)).compile t).program.lower h).queries =
      expansionReads p := by
  rw [Shared.Circuit.queries,Program.weighted_lower,listing_reads]
  simp

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Circuit
