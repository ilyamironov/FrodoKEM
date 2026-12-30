import QuantumTest

/-! A single joint distribution of answer, work and peak storage. -/
namespace Frodo.Security.QuantumPuncture.Rewind.Meter
open Public Storage Frodo.Security.SHAKEMatrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

/-- A run under two inclusive limits. The counters are ghost data and
are never revealed to the simulated adversary. -/
structure Receipt (time space : ℕ) where
  answer : Bool
  work : Fin (time + 1)
  live : Fin (space + 1)

variable {J D M S R C Z H : Type} [Fintype J] [Fintype D] [Fintype M]
  [Fintype S] [Fintype R] [Fintype C] [Fintype Z]
  {msg : H → J → M} {t h b : ℕ}
  (a : Controller J D M S R C Z H msg t h)
  (X T U PK : Type) [Fintype X] [Fintype T] [Fintype U] [Fintype PK]
  (p : Front) (r : Rates) (extra : ℕ) (hb : h ≤ b)
  (s : J → S) (w : Aux J D M S C) (body : J → C) (m : J → M) (mode : Mode)

abbrev duration (U J PK D M S C : Type) [Fintype U] [Fintype J] [Fintype PK]
    [Fintype D] [Fintype M] [Fintype S] [Fintype C] (t : ℕ) (mode : Mode)
    (p : Front) (r : Rates) :=
  limit (setup J PK D M S C (Fintype.card U) p mode) r t (2 * Fintype.card J) mode

local notation "timeCap" => duration U J PK D M S C t mode p r
local notation "spaceCap" => peak X T U J PK D M S C (Storage.Dense D M S R Z b) t mode extra
local notation "front" => setup J PK D M S C (Fintype.card U) p mode

/-- Use the work of this draw and the height of this controller, even
when either is strictly smaller than the budget. -/
def issue (hb : h ≤ b) (j : Fin (draws mode)) : PMF (Receipt timeCap spaceCap) :=
  let c := a s w body
  let result := run front r c.plan m j.val
  let mem := liveBits X T U J PK D M S C _ c m (draws mode) extra
  have ht : result.2 ≤ timeCap :=
    (time_le front r c mode j).trans (limit_mono (width_le s) _ _ _ _)
  have hw : mem ≤ spaceCap :=
    (live_bits X T U J PK D M S C _ c m _ _).le.trans
      (peak_height X T U PK extra hb mode t)
  result.1.map fun y => ⟨y,⟨result.2,Nat.lt_succ_of_le ht⟩,⟨mem,Nat.lt_succ_of_le hw⟩⟩

def clock (hb : h ≤ b) : PMF (Receipt timeCap spaceCap) :=
  match mode with
  | .once => issue a X T U PK p r extra s w body m .once hb ⟨0, Nat.zero_lt_one⟩
  | .amplified L pos =>
    letI : NeZero L := ⟨pos.ne'⟩
    (flat (Fin L)).bind fun i =>
      issue a X T U PK p r extra s w body m (.amplified L pos) hb i

theorem erase_clock (hb : h ≤ b) :
    (clock a X T U PK p r extra s w body m mode hb).map Receipt.answer =
      Public.readout (a s w body).plan m mode := by
  rw [← erase front r]
  have hmap (d : PMF Bool) : d.map (fun x => x) = d := PMF.map_id d
  cases mode with
  | once =>
    simp only [clock,issue,PMF.map_comp,Function.comp_def,hmap,output]
  | amplified L pos =>
    simp only [clock,issue,PMF.map_bind,PMF.map_comp,Function.comp_def,hmap,output]

end
end Frodo.Security.QuantumPuncture.Rewind.Meter
