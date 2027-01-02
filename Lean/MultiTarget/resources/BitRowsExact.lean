import BitRowsBudget
import BitConcrete

/-! Exact cursor and state counts for arbitrary user counts. Each of
the uf destination wires occurs once. The formula includes the two
fixed-width headers of every instruction, even on cursor commands. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8400
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p) (w : ℕ)
open Assembler Fetch
open private MatrixOracle.Demand.Binary.total from BitConcrete

private theorem sum_all {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  rw [show (List.finRange n).toFinset = Finset.univ by ext; simp]

private def cost (p : Profile) (i : Fin u) :=
  ∑ j : Fin (width p), ((finProdFinEquiv (i,j)).val + 3)

private theorem all (p : Profile) (u : ℕ) :
    2*((List.finRange u).map (cost p)).sum = slots p u*slots p u+5*slots p u := by
  rw [sum_all,← MatrixOracle.Demand.Binary.total,sum_all]
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=u) (n:=width p)),Fintype.sum_prod_type]
  rfl

private theorem tap_count (p : Profile) (w : ℕ) (i : Fin u) :
    (ins (taps p w i)).length = cost p i := by
  have ys (xs : List (Fin (slots p u))) :
      (ins (w:=slots p u+w) (p:=p) (xs.flatMap fun j =>
        capture (Fin.castAdd (w+1) j) (.inr ((finProdFinEquiv (m:=u) (n:=width p)).symm j).2))).length =
        (xs.map (fun j => j.val+3)).sum := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      rw [List.flatMap_cons,ins,List.flatMap_append,List.length_append,← ins,← ins,ih]
      simp [ins,capture,instruction,Assembler.issue,move]
  rw [taps,ys,List.map_reverse,List.sum_reverse,slice,List.map_map,sum_all]
  rfl

private theorem body_count (i : Fin u) : (body keys w i).length =
    cost p i + (6*slots p u + 22) := by
  rw [body,front,middle,front,back]
  simp only [List.length_append,List.length_cons,List.length_nil,
    startX,moveTo,headWord,instruction,Assembler.issue,move,List.length_replicate,
    Fin.val_zero,Fin.val_natAdd]
  have h := tap_count p w i
  omega

def tokenCount (u f : ℕ) :=
  ((u*f)*(u*f) + 5*(u*f))/2 + u*(6*(u*f)+22)+4

theorem tokens_exact : (tape keys w).length = tokenCount u (width p) := by
  have sum (xs : List (Fin u)) : (xs.flatMap (body keys w)).length =
      (xs.map (cost p)).sum + xs.length*(6*slots p u + 22) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,body_count,ih,
        List.length_cons,Nat.succ_mul xs.length]
      omega
  have h := all p u
  have tail : (stop p u w).length = 3 := by simp [stop,move]
  rw [skeleton,List.length_append,List.length_append,sum,tail,List.length_finRange,
    List.length_singleton,tokenCount]
  unfold slots at *
  omega

theorem states (p : Profile) (u w : ℕ) : (machine p u w).states + 2*u =
    tokenCount u (width p) * (23+2*portWidth p) + 2*(u*u*Demand.Binary.keyWidth p) + 2 := by
  have ne : Nonempty (Pub p) := Fintype.card_pos_iff.mp (by rw [Storage.pub_card]; exact pow_pos (by decide) _)
  let k : Fin u → Pub p := fun _ => Classical.choice ne
  have e := states_exact k w
  rw [Demand.Binary.encoded_size,tokens_exact] at e
  exact e

theorem concrete (gen : Frodo.KEM.Generator) (u w : ℕ) :
    let p : Profile := ⟨.l640,.standard,gen⟩
    (machine p u w).states = 7304892416*u^2 + 278819260*u + 3261046 := by
  intro p
  have pe : portWidth p = 407619 := by
    unfold portWidth keyBits
    rw [BitContract.row_length]
    unfold Figure5LimitedEncoding.bits Figure5LimitedEncoding.extra Profile.pkBytes Profile.packedBytes
    rw [show p.n = 640 by rfl, show p.secBytes = 16 by rfl, show p.d = 15 by rfl,
      show p.saltBytes = 32 by rfl, show p.seedSEBytes = 32 by rfl]
    decide
  have ke : Demand.Binary.keyWidth p = 76928 := by
    unfold Demand.Binary.keyWidth Profile.pkBytes Profile.packedBytes
    rw [show p.n = 640 by rfl,show p.d = 15 by rfl]
  have tc : tokenCount u 128 = 8960*u^2 + 342*u+4 := by
    unfold tokenCount
    rw [show (u*128)*(u*128)+5*(u*128) = (8192*u^2+320*u)*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring
  apply Nat.add_right_cancel (m:=2*u)
  rw [states,pe,ke,show width p = 128 by rfl,tc]
  ring

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
