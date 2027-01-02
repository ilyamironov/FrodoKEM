import MarkPredInput

/-! Separate the requested user's tag test from the first matching
owner's body test. The tag test connects their digest values. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumSparseStorage QuantumSparseStorage.SlotGates
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open RowCheck (SlotRow unpack tags)

variable {p : Profile} {u : ℕ} [NeZero u]

/-- The selected digest always has a representative, namely the requesting
user. The fallback case of digestOwner is therefore unreachable. -/
theorem owner_iff (dg : Fin u → Field p) (who j : Fin u) :
    Wire.digestOwner p dg (dg who) = j ↔
      dg j = dg who ∧ ∀ k, k < j → dg k ≠ dg who := by
  let pick (xs : List (Fin u)) :=
    xs.foldr (fun i old => if dg i = dg who then i else old) (0 : Fin u)
  have first (xs : List (Fin u)) (sorted : xs.Pairwise (· < ·)) (mem : who ∈ xs) :
      dg (pick xs) = dg who ∧ ∀ k ∈ xs, dg k = dg who → pick xs ≤ k := by
    induction xs with
    | nil => simp at mem
    | cons i xs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
      have step : pick (i::xs) = if dg i = dg who then i else pick xs := rfl
      rw [step]
      split
      · rename_i hit
        refine ⟨hit,?_⟩
        intro k hk _
        rcases List.mem_cons.mp hk with rfl | rest
        · exact le_rfl
        · exact (head k rest).le
      · rename_i miss
        have rest := (List.mem_cons.mp mem).resolve_left
          (fun e => miss (congrArg dg e.symm))
        obtain ⟨eq,least⟩ := ih tail rest
        refine ⟨eq,?_⟩
        intro k hk good
        rcases List.mem_cons.mp hk with rfl | rest
        · exact (miss good).elim
        · exact least k rest good
  obtain ⟨hit,least⟩ := first (List.finRange u) (List.pairwise_lt_finRange u)
    (List.mem_finRange who)
  change pick (List.finRange u) = j ↔ _
  constructor
  · rintro rfl
    exact ⟨hit,fun k lt eq => (not_le_of_gt lt) (least k (List.mem_finRange k) eq)⟩
  · rintro ⟨eq,no⟩
    exact le_antisymm (least j (List.mem_finRange j) eq) (le_of_not_gt fun lt => no _ lt hit)

variable (keys : Fin u → Pub p) (A : Fin u → MatrixOracle.Matrix p)
    (dg : Fin u → Field p) (who : Fin u) (ct : Body p) (salt : Salt p)
    (o : Option (SlotRow p)) (ans : Bits (rowBits p))
local notation "ins" => inputs keys A dg who ct salt o ans

/-- No assumption about the slot or oracle reply is needed, and no
injectivity of the digest table is assumed. -/
theorem test_iff :
    (SynthScan.test keys A dg who ct salt o ans false).flag = true ↔
      (∃ i, chosen (ins i) = true) ∧
      ∃ j, same (ins j) = true ∧ body (ins j) = true ∧
        ∀ k, k < j → same (ins k) ≠ true := by
  rw [(SynthScan.test_exact keys A dg who ct salt o ans false).1,Bool.false_xor]
  simp only [chosen,same,body,Bool.and_eq_true,decide_eq_true_eq,ne_eq]
  simp only [inputs,decide_eq_true_eq,exists_eq_left]
  by_cases tag : tags p (unpack p o).1 = tags p (true,true,dg who,salt)
  · have eq : (unpack p o).1.2.2.1 = dg who :=
      congrArg (fun t : RowCheck.TagData p => t.2.2.1) ((tags p).injective tag)
    rw [and_iff_left tag,and_iff_right tag,eq]
    constructor
    · intro ok
      obtain ⟨hit,first⟩ := (owner_iff dg who _).mp rfl
      exact ⟨_,hit,ok,first⟩
    · rintro ⟨j,hit,ok,first⟩
      rw [(owner_iff dg who j).mpr ⟨hit,first⟩]
      exact ok
  · simp [tag]

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
