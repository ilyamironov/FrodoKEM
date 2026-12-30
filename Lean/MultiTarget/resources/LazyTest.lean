import LazyStream

/-! Reindex the original Figure 5 tape and transfer the pointwise
coupling through the exact IND-CPA game. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
open Games OracleComp Figure5Game Figure5ResidualCPA DeferredSampling
open Figure5Public (addr)
open STChallenge (Counter)
open UCCAAverage (uniform_mass)
open USimulation (Within)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open private Figure5ResidualCPA.sample Figure5ResidualCPA.point_sample from SecurityProofs.Figure5.ResidualCPA

variable {PK SK C M S D R K SS : Type} {u cap : ℕ}

def pack (u : ℕ) (b : Finset Bits) (D R SS K : Type) :
    ((Fin u → K) × (b → Cell D R SS K)) ≃ Tape u b D R SS K where
  toFun x := (fun i => (x.2 i).1,fun i => (x.2 i).2.1,fun i => (x.2 i).2.2.1,x.1,
    fun i => (x.2 i).2.2.2)
  invFun x := (x.2.2.2.1, fun i => (x.1 i,x.2.1 i,x.2.2.1 i,x.2.2.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]
  [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]

def program (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (parse : D → S → Bits → Option M) (pub : Fin u → PK) : Tree (Cell D R SS K) u M C :=
  .draw (Fin u → K) fun fb =>
    stream P w dummy parse pub fb (A pub) (Hist.empty : Hist u cap (C × S)) [] []

omit [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] in
theorem program_bound (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (parse : D → S → Bits → Option M) (pub : Fin u → PK)
    (a : ℕ) (hs : Within (fun _ => 1) (A pub) a) :
    Bound (program P w dummy u cap A parse pub) (5*a+1) :=
  ⟨by omega,fun fb => stream_bound P w dummy parse pub fb (A pub) _ _ _ a _ hs (by omega)⟩

omit [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype S] [Nonempty S] [Fintype SS] [Fintype D] [Fintype R] [Fintype K] in
private theorem columns (b : Finset Bits) (T : b → Cell D R SS K) (fb : Fin u → K) :
    let outside := fun x => (defaultD D x,defaultR R K x,defaultD SS x,
      (Classical.choice (inferInstance : Nonempty (R × K))).2)
    let t := complete [] b outside T
    let tape := pack u b D R SS K (fb,T)
    (fun x => (t x).1) = digestAt tape ∧ (fun x => (t x).2.1) = coinsAt tape ∧
      (fun x => (t x).2.2.1) = finalAt tape ∧ (fun x => (t x).2.2.2) = keyAt tape := by
  intro outside t tape
  refine ⟨?_,?_,?_,?_⟩ <;> funext x <;> by_cases hx : x ∈ b <;>
    simp [t,complete,outside,tape,pack,digestAt,coinsAt,finalAt,keyAt,extend,hx]

variable [Fintype C]

theorem point_mass (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (parse : D → S → Bits → Option M) (pub : Fin u → PK)
    (ok : ∀ dg s x m, parse dg s x = some m ↔ x = addr w m s dg)
    (b : Finset Bits) (cover : addresses (program P w dummy u cap A parse pub) ⊆ b)
    (bit v : Bool) (h : Counter u cap) :
    probOutput (point P pub bit (run (program P w dummy u cap A parse pub) []) h) v =
      probOutput (point P pub bit (eventTestAt P w dummy u cap A b pub) h) v := by
  apply (ENNReal.toReal_eq_toReal_iff' probOutput_ne_top probOutput_ne_top).mp
  simp only [program,addresses,Finset.biUnion_subset] at cover
  rw [program,run,Figure5ResidualCPA.point_sample,uniform_mass,eventTestAt,randomTester,
    Figure5ResidualCPA.point_sample,uniform_mass,← mean_reindex (pack u b D R SS K),mean_prod]
  apply congrArg mean
  funext fb
  let outside := fun x => (defaultD D x,defaultR R K x,defaultD SS x,
    (Classical.choice (inferInstance : Nonempty (R × K))).2)
  rw [run_mass P pub bit v h _ [] b (cover fb (Finset.mem_univ fb)) outside]
  apply congrArg mean
  funext T
  rw [stream_exact P w dummy parse pub fb ok _ _ _ _ _ (by simp)]
  obtain ⟨d,r,f,k⟩ := columns b T fb
  rw [d,r,f,k]
  rfl

theorem game_eq (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (parse : D → S → Bits → Option M)
    (ok : ∀ dg s x m, parse dg s x = some m ↔ x = addr w m s dg)
    (b : Finset Bits) (cover : ∀ pub, addresses (program P w dummy u cap A parse pub) ⊆ b) :
    (evalDist (runROM (indCPA (base P) u cap
      (fun pub => run (program P w dummy u cap A parse pub) [])))).run =
    (evalDist (runROM (indCPA (base P) u cap (eventTestAt P w dummy u cap A b)))).run := by
  rw [closed,closed]
  apply evalDist_ext_probEvent
  intro v
  simp only [STChallenge.bitGame,branch,probOutput_bind_eq_tsum]
  simp_rw [point_mass P w dummy u cap A parse _ ok b (cover _)]

end
end Frodo.Security.Figure5Matching.Resources.Lazy
