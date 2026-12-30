import IndexReport
import IndexQuota

/-! Surcharges over the baseline unit-service model. These prices can
be zero when service work is external. They can also express a chosen
implementation cost beyond the counted call and interface traffic. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5MixtureSecurity (mean advantage)
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody

variable {W : Type} [Fintype W] [Nonempty W]

structure Prices where
  expansion : ℕ
  matrix : ℕ
  challenge : ℕ
  workspace : ℕ

def extra (p : Profile) (r : Prices) (b visits requests : ℕ) :=
  (b+visits)*r.expansion + visits*Encryption.genCalls p*r.matrix + requests*r.challenge

def pricedTime (p : Profile) (r : Prices) (src u cap b a g raw : ℕ) :=
  profileTime p src u a g u raw + extra p r b (g*u) (min (u*cap) (5*a+u+1))

def pricedSpace (p : Profile) (r : Prices) (src u a g raw : ℕ) :=
  profileSpace p src u a g u raw + r.workspace

/- The conservative service charge allows a separate expansion read
per owner. The shared-row realization also permits one read per G₂. -/
omit [Fintype W] [Nonempty W] in
theorem priced_bound (p : Profile) (std : p.variant = .standard) (r : Prices)
    (u cap b a g raw srcT srcS : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u) (x : W × Setup p)
    (pub : Fin u → Pub p) (ha : Within (fun _ => 1) (A x pub) a)
    (hg : Within publicG₂ (A x pub) g) (width : SourceWidth raw (A x pub))
    (z : Report (experiment p u cap base A x pub) .empty) (d c : ℕ) (h : Draw.Tally z.log.path d c) :
    z.calls ≤ g*u ∧ c ≤ u*cap ∧
    z.timeUsed srcT raw d + extra p r b z.calls c ≤ pricedTime p r srcT u cap b a g raw ∧
    z.spaceUsed srcS raw + r.workspace ≤ pricedSpace p r srcS u a g raw := by
  obtain ⟨calls,ht,hv⟩ := experiment_bound p std u cap a g raw srcT srcS base A x pub ha hg width z d c h
  let E := pke p (model p (matrixFamily p (base x.1)) x.2)
  have budget := program_fits (keys p u) (wire p) (split_ok p u) E
    (Vector.replicate p.secBytes 0) pub cap (A x) a g ha hg
  have quota := program_quota (keys p u) (wire p) E (Vector.replicate p.secBytes 0) pub cap (A x)
  have issued := tally_quota quota z.log h
  have steps := Draw.tally_bound z.log budget.bound h
  have limit : c ≤ min (u*cap) (5*a+u+1) := le_min issued (by omega)
  refine ⟨calls,issued,Nat.add_le_add ht ?_,Nat.add_le_add_right hv _⟩
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left calls b))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ calls))) (Nat.mul_le_mul_right _ limit)

/-- Baseline work, workspace bits and public generator calls per encryption. -/
def tariff (p : Profile) := (encTime p, encSpace p, Encryption.genCalls p)

theorem standard_prices :
    tariff ⟨.l640,.standard,.aes⟩ = (18758754, 13253000, 51200) ∧
    tariff ⟨.l640,.standard,.shake⟩ = (17081314, 13253000, 640) ∧
    tariff ⟨.l976,.standard,.aes⟩ = (42981202, 31365096, 119072) ∧
    tariff ⟨.l976,.standard,.shake⟩ = (39070370, 31365096, 976) ∧
    tariff ⟨.l1344,.standard,.aes⟩ = (80750978, 59015400, 225792) ∧
    tariff ⟨.l1344,.standard,.shake⟩ = (73325378, 59015400, 1344) := by
  decide

end
end Frodo.Security.Figure5Matching.Resources.Indexed
