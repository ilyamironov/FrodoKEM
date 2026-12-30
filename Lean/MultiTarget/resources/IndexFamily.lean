import IndexServices

/-! Polynomial preservation for a family of standard-profile reductions.
The challenger cap may be arbitrarily large. The bound only charges for
requests that can fit in the interaction. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Simulation
open Frodo.KEM (Profile)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

private def profiles : Finset Profile := {
  ⟨.l640,.standard,.aes⟩,⟨.l640,.standard,.shake⟩,
  ⟨.l640,.ephemeral,.aes⟩,⟨.l640,.ephemeral,.shake⟩,
  ⟨.l976,.standard,.aes⟩,⟨.l976,.standard,.shake⟩,
  ⟨.l976,.ephemeral,.aes⟩,⟨.l976,.ephemeral,.shake⟩,
  ⟨.l1344,.standard,.aes⟩,⟨.l1344,.standard,.shake⟩,
  ⟨.l1344,.ephemeral,.aes⟩,⟨.l1344,.ephemeral,.shake⟩ }

private theorem field_poly (p : ℕ → Profile) (f : Profile → ℕ) : Poly (fun i => f (p i)) := by
  apply (Poly.const (profiles.sup f)).of_le
  intro i
  apply Finset.le_sup (f := f)
  obtain ⟨l,v,g⟩ := p i
  cases l <;> cases v <;> cases g <;> decide

theorem polynomial (p : ℕ → Profile) (r : ℕ → Prices) (srcT srcS u cap b a g raw : ℕ → ℕ)
    (ht : Poly srcT) (hs : Poly srcS) (hu : Poly u) (hb : Poly b) (ha : Poly a)
    (hg : Poly g) (hraw : Poly raw) (hx : Poly (fun i => (r i).expansion))
    (hm : Poly (fun i => (r i).matrix)) (hc : Poly (fun i => (r i).challenge))
    (hf : Poly (fun i => (r i).workspace)) :
    Poly (fun i => pricedTime (p i) (r i) (srcT i) (u i) (cap i) (b i) (a i) (g i) (raw i)) ∧
    Poly (fun i => pricedSpace (p i) (r i) (srcS i) (u i) (a i) (g i) (raw i)) := by
  have users := userWidth_poly hu
  have cipher := (users.add (field_poly p bodyWidth)).add (field_poly p (fun x => 8*x.saltBytes))
  have digest := field_poly p (fun x => 8*x.secBytes)
  have split := field_poly p (fun x => (keys x 0).splitWidth)
  have width : Poly (fun i => cacheWidth (p i) (raw i)) := by
    apply (hraw.add (field_poly p (fun x => cacheWidth x 0))).of_le
    intro i
    unfold cacheWidth
    omega
  have t := time_poly ht hu ha hg hu users cipher split digest width digest (field_poly p encTime)
  have s := space_poly hs hu ha hg hu users cipher split digest width digest (field_poly p encSpace)
  have requests : Poly (fun i => min (u i*cap i) (5*a i+u i+1)) :=
    ((((Poly.const 5).mul ha).add hu).add (Poly.const 1)).of_le (fun _ => min_le_right ..)
  have visits := hg.mul hu
  exact ⟨t.add ((((hb.add visits).mul hx).add
    ((visits.mul (field_poly p Encryption.genCalls)).mul hm)).add (requests.mul hc)),s.add hf⟩

end
end Frodo.Security.Figure5Matching.Resources.Indexed
