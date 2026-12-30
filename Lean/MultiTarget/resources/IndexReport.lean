import IndexProfile
import IndexTotal

/-! End-to-end accounting for the measured test. Source costs include
private computation and private draws. The external challenger implements
its own encryption. Unit prices for public services can be increased. -/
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

def profileTime (p : Profile) (src u a g mult raw : ℕ) :=
  let k := keys p u
  time src u a g mult k.userWidth k.cipherWidth k.splitWidth k.digestWidth
    (cacheWidth p raw) (8*p.secBytes) (encTime p)

def profileSpace (p : Profile) (src u a g mult raw : ℕ) :=
  let k := keys p u
  space src u a g mult k.userWidth k.cipherWidth k.splitWidth k.digestWidth
    (cacheWidth p raw) (8*p.secBytes) (encSpace p)

def scratch (p : Profile) (u raw : ℕ) :=
  let k := keys p u
  4*(cacheWidth p raw+k.userWidth+k.cipherWidth+k.splitWidth+k.digestWidth+8*p.secBytes+1)

variable {p : Profile} {u : ℕ} {prog : Plan (Draw.Payload p) u (Field p) (Body p)}

/-- The draw count reserves a complete challenge for each non-cache draw,
so even an early stop is covered. The cache and controller costs are
read from the same report. -/
def Report.timeUsed (z : Report prog .empty) (src raw draws : ℕ) :=
  src + z.work + z.calls * encTime p + z.log.work +
    2*Draw.total p u z.log.fresh draws + (2*cacheWidth p raw+5)*z.log.steps

def Report.spaceUsed (z : Report prog .empty) (src raw : ℕ) :=
  src + z.growth + z.log.allocations + z.log.bits + z.log.fresh*Draw.cellBits p +
    u*(8*p.secBytes) + encSpace p + scratch p u raw

theorem report_bound (std : p.variant = .standard) (a g m raw srcT srcS : ℕ)
    (fit : prog.Fits (5*a+u+1)
      (a*rate (keys p u)+g*m*visit (keys p u)+u*warmRate (keys p u))
      (a*growth (keys p u)+g*m*((keys p u).cipherWidth+1)+u*((keys p u).digestWidth+4)) (g*m))
    (narrow : keyWidth prog.tree ≤ cacheWidth p raw)
    (z : Report prog .empty) (d c : ℕ) (h : Draw.Tally z.log.path d c) :
    z.calls ≤ g*m ∧ z.timeUsed srcT raw d ≤ profileTime p srcT u a g m raw ∧
      z.spaceUsed srcS raw ≤ profileSpace p srcS u a g m raw := by
  obtain ⟨hw,hv,hc⟩ := z.fits fit
  obtain ⟨hn,hk,hf,ht,hs⟩ := z.log.bound fit.bound
  have rr := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 narrow) 3)) 1)
  have vv := hs.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right narrow 1))
  have rng := Draw.total_bound p std z.log fit.bound h
  let k := keys p u
  refine ⟨hc, ?_, ?_⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _).trans
      (total_time srcT u a g m k.userWidth k.cipherWidth k.splitWidth k.digestWidth
        (cacheWidth p raw) (8*p.secBytes) (encTime p) _ _ _ _ hw hc rr rng)
  · unfold Report.spaceUsed
    rw [Draw.cellBits_standard p std]
    exact total_space srcS u a g m k.userWidth k.cipherWidth k.splitWidth k.digestWidth
      (cacheWidth p raw) (8*p.secBytes) (encSpace p) _ _ _ _ hv vv (hk.trans (Nat.mul_le_mul_right _ narrow)) hf

omit [Fintype W] [Nonempty W] in
theorem experiment_bound (p : Profile) (std : p.variant = .standard) (u cap a g raw srcT srcS : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u) (x : W × Setup p)
    (pub : Fin u → Pub p) (ha : Within (fun _ => 1) (A x pub) a)
    (hg : Within publicG₂ (A x pub) g) (width : SourceWidth raw (A x pub))
    (z : Report (experiment p u cap base A x pub) .empty) (d c : ℕ) (h : Draw.Tally z.log.path d c) :
    z.calls ≤ g*u ∧ z.timeUsed srcT raw d ≤ profileTime p srcT u a g u raw ∧
      z.spaceUsed srcS raw ≤ profileSpace p srcS u a g u raw := by
  let E := pke p (model p (matrixFamily p (base x.1)) x.2)
  exact report_bound std a g u raw srcT srcS
    (program_fits (keys p u) (wire p) (split_ok p u) E (Vector.replicate p.secBytes 0) pub
      cap (A x) a g ha hg)
    (profile_width p u cap raw E _ pub (A x) width) z d c h

end
end Frodo.Security.Figure5Matching.Resources.Indexed
