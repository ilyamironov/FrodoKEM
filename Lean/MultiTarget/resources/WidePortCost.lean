import WidePortFull
import WideCost

namespace Frodo.Security.SeedOnly.UniformGate.WidePort
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Figure5LimitedEncoding QuantumLimitedBitCost
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8600
set_option maxHeartbeats 110000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Simulation PrivateCoins Assembly Physical.Suffix MatrixOracle
namespace Full
open Physical.HeaderGate (Along)
variable {p : Profile} {w q : ℕ}

/-! Whole-list account. Each private instruction is charged at the
reversible machine's actual count, even on an unencoded address. A shared
instruction pays for the forward and reverse switches and one row query.
The one-bit pin gates have no hidden header scan. -/
def fee (c : Coins p q) : Op p w → ℕ
  | .localGate g => blockPhysical q (Wide.one g)
  | .tap j i => (tap w (Wide.extra p) j i).gates (portWidth p)
  | .drive j l i => (drive w (Wide.extra p) j l i).gates (portWidth p)
  | .privateHash => (machine c (fun _ => false) (fun _ => false)).2
  | .shared => 2 * Switch.pattern.length * (8*p.seedSEBytes) + (shared p w (Wide.extra p)).queries

def rate (m b s q : ℕ) :=
  (17*m+15)*localRate m + 1 + queryWork q b + 6*s+1

theorem private_fee (c : Coins p q) (x : Bits (bits p)) (y : Bits (p.secBytes*8)) :
    fee c (Op.privateHash (w:=w)) = (machine c x y).2 ∧
    (machine c x y).2 ≤ queryWork q (bits p) := by
  rw [fee,(measured c _ _).2,(measured c _ _).2]
  exact ⟨rfl,hash_cost p q⟩

variable (c : Coins p q)
private theorem plain (xs : List (Op p w)) (ok : Wide.IsLocal xs) :
    ((block xs).lower (PrivateCoins.eval c)).queries = 0 ∧
    blockPhysical q xs ≤ xs.length * localRate (portWidth p) + 1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [blockPhysical]⟩
  | cons g xs ih =>
    obtain ⟨l,rfl⟩ := ok g List.mem_cons_self
    obtain ⟨h1,h2⟩ := ih (fun g hg => ok g (List.mem_cons_of_mem _ hg))
    constructor
    · change 0 + ((block xs).lower (PrivateCoins.eval c)).queries = _
      rw [h1]
    · rw [blockPhysical,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Op.physical]
      unfold blockPhysical at h2
      have := (l.price (portWidth p)).1
      omega

theorem per_gate (g : Op p w) :
    (lower c g).queries = (g.lower.lower (PrivateCoins.eval c)).queries ∧
    fee c g ≤ rate (portWidth p) (bits p) (8*p.seedSEBytes) q := by
  unfold rate
  cases g with
  | localGate l =>
    obtain ⟨a,b⟩ := plain c (Wide.one l) (Wide.one_local l)
    refine ⟨a,?_⟩
    have t := Nat.mul_le_mul_right (localRate (portWidth p)) (Wide.one_length l)
    unfold Wide.expansion at t
    rw [fee]
    omega
  | tap j i =>
    refine ⟨rfl,?_⟩
    rw [fee,tap_cost]; omega
  | drive j l i =>
    refine ⟨rfl,?_⟩
    rw [fee,drive_cost]; omega
  | shared =>
    refine ⟨rfl,?_⟩
    rw [fee,(shared_price p w (Wide.extra p)).2.2]
    omega
  | privateHash =>
    refine ⟨rfl,?_⟩
    rw [fee,(measured c _ _).2]
    have := hash_cost p q
    omega

def bill (xs : List (Op p w)) := (xs.map (fee c)).sum + 1

theorem cost (xs : List (Op p w)) :
    (compile c xs).queries = ((block xs).lower (PrivateCoins.eval c)).queries ∧
    bill c xs ≤ xs.length * rate (portWidth p) (bits p) (8*p.seedSEBytes) q + 1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [bill]⟩
  | cons g xs ih =>
    have eq := per_gate c g
    constructor
    · exact congrArg₂ (· + ·) eq.1 ih.1
    · have h := ih.2
      unfold bill at h ⊢
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega

def space (m w q b : ℕ) :=
  m + ((m+w)+(m+3)) + (m+1) + seedBits q b + queryWork q b

theorem footprint (p : Profile) (w q : ℕ) :
    portWidth p + (Wide.span p w+1) + (portWidth p+1) +
      seedBits q (bits p) + Horner.scratch p (2*q) ≤
    space (portWidth p) w q (bits p) := by
  have hs := Horner.scratch_bound p (2*q)
  have ht := hash_cost p q
  unfold space Wide.span
  omega


/-- A row primitive with an additional implementation tariff is charged
once for each actual shared query. -/
theorem priced (xs : List (Op p w)) (tariff : ℕ) :
    let calls := (compile c xs).queries
    calls ≤ xs.length ∧
    bill c xs + calls*tariff ≤
      xs.length*(rate (portWidth p) (bits p) (8*p.seedSEBytes) q + tariff) + 1 := by
  intro calls
  have count : ((block xs).lower (PrivateCoins.eval c)).queries ≤ xs.length := by
    clear calls
    induction xs with
    | nil => exact le_rfl
    | cons g xs ih =>
      change (g.lower.lower (PrivateCoins.eval c)).queries +
        ((block xs).lower (PrivateCoins.eval c)).queries ≤ _
      rw [List.length_cons,Nat.add_comm]
      refine Nat.add_le_add ih ?_
      cases g <;> first | exact le_rfl | exact Nat.zero_le _
  have cl : calls ≤ xs.length := (cost c xs).1.le.trans count
  refine ⟨cl,?_⟩
  rw [Nat.mul_add, Nat.add_right_comm (xs.length * rate _ _ _ _) (xs.length * tariff) 1]
  exact Nat.add_le_add (cost c xs).2 (Nat.mul_le_mul_right _ cl)

theorem polynomial {m b s w q t l : ℕ → ℕ} (hm : Poly m) (hb : Poly b) (hs : Poly s)
    (hw : Poly w) (hq : Poly q) (ht : Poly t) (hl : Poly l) :
    Poly (fun n => l n * (rate (m n) (b n) (s n) (q n) + t n) + 1) ∧
    Poly (fun n => space (m n) (w n) (q n) (b n)) := by
  have one := Poly.const 1
  have h := finite_coins hq hb
  have exp := ((Poly.const 17).mul hm).add (Poly.const 15)
  have loc := (exp.mul (localRate_poly hm)).add one
  have fee := ((loc.add h.1).add ((Poly.const 6).mul hs)).add one
  have cell := hm.add ((hm.add hw).add (hm.add (Poly.const 3)))
  exact ⟨(hl.mul (fee.add ht)).add one,((cell.add (hm.add one)).add h.2).add h.1⟩

end Full
end
end Frodo.Security.SeedOnly.UniformGate.WidePort
