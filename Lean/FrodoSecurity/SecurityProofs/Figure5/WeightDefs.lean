import SecurityProofs.Figure5.ResidualAverage
import SecurityProofs.Figure5.WeightVisits

/-! Public visit counts on a common finite oracle tape. This tape can be
chosen independently of the seed-expansion table. The secret key only
enters the per-user failure rate, after the public simulation. -/
namespace Frodo.Security.Figure5Matching
open Games OracleComp Figure5Game DeferredSampling
open UCCAAverage (expect)
open scoped Classical
noncomputable section

variable {PK SK C M S D R K SS : Type} [Fintype M] [Fintype R]

/-- Conditional failure rate of one user, maximized over messages. -/
def userRate (P : ExplicitPKE PK SK C M R) (pair : PK × SK) : ℝ :=
  failureRate P (fun _ : Fin 1 => pair)

variable [DecidableEq C] [DecidableEq S] [Nonempty M] [Fintype S] [Nonempty S]
  [Nonempty R] [Fintype K] [Nonempty K] [Fintype SS] [Nonempty SS] [Fintype D] [Nonempty D]

/-- Count the visits to each user's public derivation inputs. Abstain on
digest collisions, already paid for by a separate term in the reduction. -/
def visitsAt (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits) (pub : Fin u → PK)
    (i : Fin u) : ℝ :=
  mean fun x : Tape u b D R SS K =>
    if Function.Injective (fun j => digestAt x (w.pk (pub j))) then
      visits (tagged w (digestAt x) pub) (fun j => P.encrypt (pub j)) (coinsAt x)
        (control P w cap A x pub) ∅ i
    else 0

/-- Expected failure contribution, before normalization by the public
derivation cap. No mass is assigned to an unused slot. -/
def weighted [Fintype PK] [Fintype SK] (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (u cap : ℕ) (A : Attack u PK D R K SS C S) (b : Finset Bits) : ℝ :=
  expect (STEventTrace.keys P.keygen u) fun ps =>
    ∑ i, visitsAt P w u cap A b (fun j => (ps j).1) i * userRate P (ps i)

end
end Frodo.Security.Figure5Matching
