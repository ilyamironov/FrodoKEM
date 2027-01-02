import MatFetchAll
import UniformTariff
import StructPortTape

/-! A projected loader. The input is the requested list of bits, never
a permutation of the whole oracle. The list may contain duplicates.
Address grouping and output placement are computed on the request list.
One control wire and the two ports are reused across all requests. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Fetch RewindAmplify
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a : ℕ} (e : Fin a → Location p)

def rows : List (RowID p) := ((List.finRange a).map (rowOf ∘ e)).dedup
def targets (r : RowID p) := (List.finRange a).filter fun i => decide (rowOf (e i) = r)

theorem covers (i : Fin a) : rowOf (e i) ∈ rows e := by
  unfold rows
  rw [List.mem_dedup]
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem rows_nodup : (rows e).Nodup := List.nodup_dedup _
theorem rows_le : (rows e).length ≤ a := by
  simpa [rows] using (List.dedup_sublist (l:=(List.finRange a).map (rowOf ∘ e))).length_le

theorem targets_nodup (r : RowID p) : (targets e r).Nodup :=
  (List.nodup_finRange _).filter _

theorem target (r : RowID p) (i : Fin a) : i ∈ targets e r ↔ rowOf (e i) = r := by
  simp [targets]

theorem target_count : ((rows e).map (fun r => (targets e r).length)).sum = a := by
  rw [← List.sum_toFinset _ (rows_nodup e)]
  have eq (r : RowID p) : (targets e r).length =
      ∑ _i ∈ Finset.univ.filter (fun i => rowOf (e i) = r), (1 : ℕ) := by
    have same : Finset.univ.filter (fun i => rowOf (e i) = r) = (targets e r).toFinset := by
      ext i; simp [target]
    rw [same,List.sum_toFinset _ (targets_nodup e r)]
    simp
  simp_rw [eq]
  have h := Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ : Finset (Fin a)))
    (t:=(rows e).toFinset) (g:=fun i => rowOf (e i))
    (fun i _ => List.mem_toFinset.mpr (covers e i)) (fun _ => 1 : Fin a → ℕ)
  simpa using h

variable (w : ℕ)
def program := gatherAt e (targets e) w (rows e)

theorem loaded (h : Tape p) (T : Table p) :
    Pull h T (program e w) (initial p (a+(w+1)))
      (view p a w (bit h T ∘ e,initial p (w+1))) := by
  have init := gatherAt_ok e (targets e) (targets_nodup e) (target e) h T w _ (rows_nodup e)
  have same : staged e h T (selected e (rows e).toFinset) = bit h T ∘ e := by
    funext i; simp [staged,selected,covers]
  rwa [same] at init

/-- A projection from the reference full bank. No equivalence or
enumeration of the address space is used to generate the program. -/
theorem projected {m : ℕ} (idx : Fin m ≃ Location p) (h : Tape p) (T : Table p) :
    bit h T ∘ e = Fetch.saved idx h T ∘ (idx.symm ∘ e) := by
  funext i; simp [Fetch.saved]

def tokens := StructPort.stream (w:=a+w) (program e w)

theorem parsed (h : Tape p) (T : Table p) :
    let s := parse (a+w) (tokens e w)
    prepared (gate h T s.boot) s.initial =
      Loader.vector (view p a w (bit h T ∘ e,initial p (w+1))) := by
  unfold tokens StructPort.stream
  rw [Assembler.parse_emit]
  exact (loaded e w h T).start

theorem size : (program e w).length = a + 8 * (rows e).length := by
  have step (r : RowID p) :
      (batchAt e w r (targets e r)).length = (targets e r).length + 8 := by
    simp [batchAt,ask,samples,sampleBit,capture,List.length_flatMap]
  rw [program,gatherAt,List.length_flatMap,List.map_reverse,List.sum_reverse]
  simp_rw [step]
  have split (rs : List (RowID p)) :
      (rs.map (fun r => (targets e r).length + 8)).sum =
        (rs.map (fun r => (targets e r).length)).sum + 8 * rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; omega
  rw [split,target_count]

theorem tape_le : (tokens e w).length ≤ (3*(a+w)+6)*(9*a+1) := by
  refine (StructPort.stream_length (w:=a+w) (program e w)).trans (Nat.mul_le_mul_left _ ?_)
  rw [size]
  have := rows_le e
  omega

def sumPrice (price : Op p (a+(w+1)) → ℕ) (xs : List (Op p (a+(w+1)))) :=
  (xs.map price).sum

/-- Exact billing of each emitted operation. The wrapper pays for
two queries, two controlled header swaps and four X gates. -/
theorem bill (price : Op p (a+(w+1)) → ℕ) (tapCost swapCost xCost : ℕ)
    (tap : ∀ j i, price (.tap j i) = tapCost)
    (swap : ∀ r s i, price (.localGate (.swap r s i)) = swapCost)
    (flip : ∀ i, price (.localGate (.x i)) = xCost) :
    sumPrice w price (program e w) =
      a * tapCost + (rows e).length * (2*swapCost + 4*xCost) +
        2*((rows e).map (fun r => price (query (a+(w+1)) r))).sum := by
  have copy (l : List (Fin a)) :
      ((samples e w l).map price).sum = l.length * tapCost := by
    induction l with
    | nil => simp [samples]
    | cons i l ih =>
      rw [samples,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.map_append,
        List.sum_append,← samples,ih,List.length_cons,Nat.succ_mul]
      simp [sampleBit,capture,tap]
  have each (r : RowID p) :
      ((batchAt e w r (targets e r)).map price).sum =
        (targets e r).length*tapCost + (2*swapCost+4*xCost) + 2*price (query (a+(w+1)) r) := by
    simp only [batchAt,ask,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,copy,swap,flip]
    omega
  have total (rs : List (RowID p)) :
      ((gatherAt e (targets e) w rs).map price).sum =
        (rs.map (fun r => (targets e r).length)).sum*tapCost +
        rs.length*(2*swapCost+4*xCost) + 2*(rs.map (fun r => price (query (a+(w+1)) r))).sum := by
    induction rs with
    | nil => simp [gatherAt]
    | cons r rs ih =>
      rw [gatherAt,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.map_append,
        List.sum_append,← gatherAt,ih,each]
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul]
      omega
  rw [sumPrice,program,total,target_count]

def requestPrice (v x : ℕ) : RowID p → ℕ
  | .inl _ => x
  | .inr _ => v

theorem oracle_bill (v x : ℕ) :
    (block (program e w)).weighted v x 0 = 2 * ((rows e).map (requestPrice v x)).sum := by
  let price (op : Op p (a+(w+1))) := op.lower.weighted v x 0
  have eq (xs : List (Op p (a+(w+1)))) :
      (block xs).weighted v x 0 = sumPrice w price xs := by
    induction xs with
    | nil => rfl
    | cons o xs ih => exact congrArg (price o + ·) ih
  have fees : (fun r => price (query (a+(w+1)) r)) = requestPrice (p:=p) v x := by
    funext r; cases r <;> rfl
  rw [eq,bill e w price 0 0 0 (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl),fees]
  simp

theorem primitive_bill (d : ℕ) :
    blockPhysical d (program e w) =
      a + (rows e).length * (2*localRate (portWidth p)+4) +
        2*((rows e).map (requestPrice ((Op.privateHash (p:=p) (w:=a+(w+1))).physical d) 1)).sum + 1 := by
  have fees : (fun r : RowID p => (query (a+(w+1)) r).physical d) =
      requestPrice ((Op.privateHash (p:=p) (w:=a+(w+1))).physical d) 1 := by
    funext r; cases r <;> rfl
  change sumPrice w (Op.physical d) (program e w) + 1 = _
  rw [bill e w _ 1 (localRate (portWidth p)) 1 (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl),fees]
  simp

theorem limit (d : ℕ) :
    blockPhysical d (program e w) ≤ a +
      a * (2*localRate (portWidth p)+4) + 2*(a*queryWork d (Figure5LimitedEncoding.bits p))+1 := by
  let v := (Op.privateHash (p:=p) (w:=a+(w+1))).physical d
  let k := queryWork d (Figure5LimitedEncoding.bits p)
  have cap (r : RowID p) : requestPrice v 1 r ≤ k := by
    cases r with
    | inr => exact UniformGate.hash_cost p d
    | inl =>
      change 1 ≤ queryWork d (Figure5LimitedEncoding.bits p)
      unfold queryWork Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra
      omega
  have bound (xs : List (RowID p)) : (xs.map (requestPrice v 1)).sum ≤ xs.length*k := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (cap x)
  rw [primitive_bill]
  have r := rows_le e
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ r) _)
    (Nat.mul_le_mul_left _ ((bound _).trans (Nat.mul_le_mul_right _ r)))) _
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Demand
