import MatPrinted

/-! The length cost of the dense implementation is unavoidable for
this particular printer. This says nothing about other implementations
of the same controller. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Simulation
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxHeartbeats 480000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a w q : ℕ}

namespace Circuit

private theorem count_min (U : Unitary (Register p w)) :
    2^w ≤ (TwoLevel.split U).length := by
  have le : 2^w ≤ Fintype.card (Register p w) := by
    let e : Bits w ↪ Register p w := ⟨fun x => ((initial p w).1,x),fun _ _ h => congrArg Prod.snd h⟩
    simpa only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      using Fintype.card_le_of_embedding e
  rw [TwoLevel.split_length]
  apply le.trans
  generalize Fintype.card (Register p w) = d
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.le_mul_self d
  omega

theorem boot_min (e : Fin a ≃ Fetch.Location p)
    (V : Loader.Mem p → LocalPlan (Register p (w+1)) q) :
    2^dim a w ≤ (expand (listing (w:=w) e V)).boot.length := by
  simp only [expand, listing, ops, split, List.flatMap_append, List.length_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, splitOne, List.length_map]
  exact (count_min _).trans (Nat.le_add_left _ _)

end Circuit
namespace Printed
open Source Wire
local instance packetFinite' (p : Profile) (u c : ℕ) : Finite (PublicData p u c) :=
  Physical.finite_public p u c

variable {users work : ℕ → ℕ} (f : Source.Family p users work)
    [LinearOrder (Derive p)]

theorem tape_min (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users n) cap) :
    2^board p (work n) (f.uniform.time n) ≤ (PulseTape.tape (program f n cap) z).length := by
  rw [PulseTape.tape_size,Circuit.SplitListing.size]
  have h : 2^board p (work n) (f.uniform.time n) ≤ (program f n cap z).boot.length :=
    Circuit.boot_min (w:=width p (work n) (f.uniform.time n)) (index p)
      (controllers f n cap z.1 z.2)
  omega

private theorem not_poly_two : ¬ Poly (fun n => 2^n) := by
  rintro ⟨a,k,b⟩
  have tend := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).const_mul
    (2*(a:ℝ))
  rw [mul_zero] at tend
  obtain ⟨n,hn,h⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (tend.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change 2*(a:ℝ) * ((↑(i+1:ℕ) : ℝ)^k / 2^(i+1)) < 1 at h
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,pow_succ] at h
  have le : (2:ℝ)^i ≤ a * (↑(i+1:ℕ) : ℝ)^k := by exact_mod_cast b i
  linarith

theorem tape_not_poly [∀ i, NeZero (users i)] (caps : ℕ → ℕ) [∀ i, NeZero (caps i)]
    (z : ∀ i, Packet p (users i) (caps i)) (growth : ∀ i, i ≤ work i + f.uniform.time i) :
    ¬ Poly (fun i => (PulseTape.tape (program f i (caps i)) (z i)).length) := by
  intro h
  apply not_poly_two
  refine h.of_le fun i => le_trans ?_ (tape_min f i (caps i) (z i))
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  refine (growth i).trans ?_
  unfold board Circuit.dim Fetch.space width Translate.width Physical.extra Physical.tableWidth
  rw [Nat.mul_add _ 1, Nat.mul_one]
  omega

end Printed
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
