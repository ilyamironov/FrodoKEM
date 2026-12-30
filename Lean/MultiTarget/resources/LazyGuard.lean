import LazyLocal

/-! Exact comparison with any prescribed finite tape, including the
original gaussRows. Only this guarded variant needs a membership oracle. -/
namespace Frodo.Security.Figure5Matching.Resources.Lazy
open Games OracleComp Figure5Game Figure5ResidualCPA DeferredSampling
open Figure5Public (addr)
open STChallenge (Counter)
open UCCAAverage (uniform_mass)
open USimulation (Within)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open private Figure5ResidualCPA.sample Figure5ResidualCPA.point_sample from SecurityProofs.Figure5.ResidualCPA
open private columns from LazyTest

variable {O PK SK C M S D R K SS : Type} {u cap : ℕ}

def restrict (b : Finset Bits) (out : Bits → O) : Tree O u M C → Tree O u M C
  | .done v => .done v
  | @Tree.draw _ _ _ _ X _ _ k => .draw X fun z => restrict b out (k z)
  | .challenge i m n k => .challenge i m n fun c => restrict b out (k c)
  | .read x k => if x ∈ b then .read x fun z => restrict b out (k z)
    else restrict b out (k (out x))

theorem restrict_bound (b : Finset Bits) (out : Bits → O) (a : Tree O u M C)
    (m n : ℕ) (h : Bound a m) (le : m ≤ n) : Bound (restrict b out a) n := by
  induction a generalizing m n with
  | done => trivial
  | draw _ _ ih | challenge _ _ _ _ ih =>
    obtain ⟨pos,rest⟩ := h
    exact ⟨by omega,fun z => ih z _ _ (rest z) (by omega)⟩
  | read x k ih =>
    obtain ⟨pos,rest⟩ := h
    rw [restrict]
    split
    · exact ⟨by omega,fun z => ih z _ _ (rest z) (by omega)⟩
    exact ih _ _ _ (rest _) (by omega)

theorem restrict_addresses [Fintype O] [Fintype C] (b : Finset Bits) (out : Bits → O)
    (a : Tree O u M C) : addresses (restrict b out a) ⊆ b := by
  induction a with
  | done => simp [restrict,addresses]
  | draw _ _ ih | challenge _ _ _ _ ih =>
    simp only [restrict,addresses,Finset.biUnion_subset]
    exact fun x _ => ih x
  | read x k ih =>
    rw [restrict]
    split
    next hx =>
      simp only [addresses,Finset.insert_subset_iff,Finset.biUnion_subset]
      exact ⟨hx,fun y _ => ih y⟩
    exact ih _

theorem restrict_fixed (b : Finset Bits) (out : Bits → O) (T : b → O) (a : Tree O u M C) :
    fixed (complete [] b out T) (restrict b out a) = fixed (complete [] b out T) a := by
  induction a with
  | done => rfl
  | draw _ _ ih | challenge _ _ _ _ ih =>
    simp only [restrict,fixed,ih]
  | read x k ih =>
    rw [restrict]
    split
    · rw [fixed,fixed,ih]
    next hx =>
      have outside : complete [] b out T x = out x := by simp [complete,extend,hx]
      rw [fixed,outside,ih]

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]
  [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K] [Fintype C]

def offTable (D R SS K : Type) [Nonempty D] [Nonempty R] [Nonempty SS] [Nonempty K] :
    Bits → Cell D R SS K := fun x =>
  (defaultD D x,defaultR R K x,defaultD SS x,(Classical.choice (inferInstance : Nonempty (R × K))).2)

theorem restricted_point (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (parse : D → S → Bits → Option M) (pub : Fin u → PK)
    (ok : ∀ dg s x m, parse dg s x = some m ↔ x = addr w m s dg)
    (b : Finset Bits) (bit v : Bool) (h : Counter u cap) :
    probOutput (point P pub bit
      (run (restrict b (offTable D R SS K) (program P w dummy u cap A parse pub)) []) h) v =
      probOutput (point P pub bit (eventTestAt P w dummy u cap A b pub) h) v := by
  apply (ENNReal.toReal_eq_toReal_iff' probOutput_ne_top probOutput_ne_top).mp
  rw [run_mass P pub bit v h _ [] b (restrict_addresses _ _ _) (offTable D R SS K)]
  simp_rw [restrict_fixed]
  rw [eventTestAt,randomTester,Figure5ResidualCPA.point_sample,uniform_mass,
    ← mean_reindex (pack u b D R SS K),mean_prod]
  simp only [program,fixed,Figure5ResidualCPA.point_sample,uniform_mass]
  rw [mean_comm (X:=↥b → Cell D R SS K)]
  apply congrArg mean
  funext fb
  apply congrArg mean
  funext T
  rw [stream_exact P w dummy parse pub fb ok _ _ _ _ _ (by simp)]
  obtain ⟨d,r,f,k⟩ := columns b T fb
  unfold offTable
  rw [d,r,f,k]
  rfl

theorem restricted_eq (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (parse : D → S → Bits → Option M)
    (ok : ∀ dg s x m, parse dg s x = some m ↔ x = addr w m s dg)
    (b : Finset Bits) :
    (evalDist (runROM (indCPA (base P) u cap (fun pub =>
      run (restrict b (offTable D R SS K) (program P w dummy u cap A parse pub)) [])))).run =
    (evalDist (runROM (indCPA (base P) u cap (eventTestAt P w dummy u cap A b)))).run := by
  rw [closed,closed]
  apply evalDist_ext_probEvent
  intro v
  simp only [STChallenge.bitGame,branch,probOutput_bind_eq_tsum]
  simp_rw [restricted_point P w dummy u cap A parse _ ok b]

end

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
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 10000
attribute [local instance] bytesSampler keyFintype secretFintype finiteBody


variable {W : Type} [Fintype W] [Nonempty W]

def restrictedProgram (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :=
  restrict (gaussRows p u cap base A) (offTable (Field p) (Seed p) (Field p) (Field p))
    (experiment p u cap base A x pub)

def guarded (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :=
  run (restrictedProgram p u cap base A x pub) []

theorem guarded_shared (p : Profile) (u cap : ℕ) (base : W → Primitives)
    (A : W × Setup p → Attacker p u) :
    let family := fun w => matrixFamily p (base w)
    let E := fun x : W × Setup p => pke p (model p (family x.1) x.2)
    sharedCPA (jointSetup W p) E u cap (guarded p u cap base A) =
      sharedCPA (jointSetup W p) E u cap (fun x : W × Setup p =>
        profileTest p u cap (family x.1) (fun s => A (x.1,s)) (gaussRows p u cap base A) x.2) := by
  intro family E
  unfold sharedCPA NoiseMixture.mixture
  apply congrArg (PMF.bind (jointSetup W p))
  funext x
  exact restricted_eq (E x) (wire p) (Vector.replicate p.secBytes 0 : Field p)
    u cap (A x) (parseRow p) (parseRow_ok p) _

/-- This specialization uses the original weighted hypothesis. Membership
checks in gaussRows are a separate cost for this variant. -/
theorem cca_joint_guarded (p : Profile) (std : p.variant = .standard) (u cap q qF qD : ℕ)
    (base : W → Primitives) (A : W × Setup p → Attacker p u)
    (hg : ∀ x pp, Within publicG₂ (A x pp) q) (hF : ∀ x pp, Within publicF (A x pp) qF)
    (hd : ∀ x pp, Within decapsCost (A x pp) qD)
    (price width : ℕ)
    (ok : gaussGame p u cap base A none = 0) (f : ℝ) (hf : 0 ≤ f)
    (hW : mean (jointSetup W p) (fun x => weighted (pke p (model p (matrixFamily p (base x.1)) x.2))
      (wire p) u cap (A x) (gaussRows p u cap base A)) ≤ (q : ℝ)*f)
    (budget : {a : ℕ // ∀ x pp, Within (fun _ => 1) (A x pp) a} :=
      ⟨sourceSteps p u A, sourceSteps_bound p u A⟩) :
    let n := 5*budget.val+1
    let family := fun w => matrixFamily p (base w)
    let B := guarded p u cap base A
    let E := fun x : W × Setup p => pke p (model p (family x.1) x.2)
    (∀ x pub, Checked price (restrictedProgram p u cap base A x pub) [] (work price n) n ∧
      width*n + width ≤ space width n) ∧
    ∃ legal : sharedCPA (jointSetup W p) E u cap B none = 0,
      let M := (2 : ℝ)^(8*p.secBytes)
      let τ := 1 + ((u*cap).choose 2 : ℝ) / M^2
      advantage (gaussGame p u cap base A) ok ≤
        advantage (sharedCPA (jointSetup W p) E u cap B) legal + (q : ℝ)*f +
          (((q : ℝ)+qF+qD+3)*τ + (u.choose 2 : ℝ))/M := by
  intro n family B E
  refine ⟨fun x pub => run_checked price width _ n
    (restrict_bound _ _ _ n n
      (program_bound (E x) (wire p) (Vector.replicate p.secBytes 0 : Field p)
        u cap (A x) (parseRow p) pub budget.val (budget.property x pub)) le_rfl), ?_⟩
  unfold B
  rw [guarded_shared p u cap base A]
  exact cca_joint_compact p std u cap q qF qD base A hg hF hd ok f hf hW

end

section
variable {O PK SK C M S D R K SS X : Type} {u cap : ℕ}

/-- A challenge consumes exactly one slot of the indicated user. -/
def Quota : Tree O u M C → (Fin u → ℕ) → Prop
  | .done _, _ => True
  | @Tree.draw _ _ _ _ _ _ _ k, n => ∀ z, Quota (k z) n
  | .read _ k, n => ∀ z, Quota (k z) n
  | .challenge i _ _ k, n =>
    0 < n i ∧ ∀ c, Quota (k c) (fun j => if j=i then n j - 1 else n j)

theorem restrict_quota (b : Finset Bits) (out : Bits → O) (a : Tree O u M C)
    (n : Fin u → ℕ) (h : Quota a n) : Quota (restrict b out a) n := by
  induction a generalizing n with
  | done => trivial
  | draw _ _ ih => exact fun z => ih z _ (h z)
  | challenge _ _ _ _ ih => exact ⟨h.1,fun z => ih z _ (h.2 z)⟩
  | read x k ih =>
    rw [restrict]
    split
    · exact fun z => ih z _ (h z)
    exact ih _ _ (h _)

/-- When all logged encryptions passing the parser decrypt correctly,
the first match already equals the exact reference choice. This lemma
does not assume the property for arbitrary logs. -/
theorem first_on_clean [DecidableEq C] (w : Wire PK C M S D K K)
    (parse : D → S → Bits → Option M) (enc : M → R → C) (dec : C → M)
    (dg : D) (ct : C × S) (q : Log R)
    (clean : ∀ e ∈ q, ∀ m, parse dg ct.2 e.1 = some m → dec (enc m e.2) = m) :
    answer w parse enc dg ct q =
      (scan parse enc dg ct q).head?.map (fun m => addr w m ct.2 dg) := by
  have single : ∀ m ∈ scan parse enc dg ct q, dec ct.1 = m := by
    intro m hm
    rw [scan,List.mem_filterMap] at hm
    obtain ⟨e,he,test⟩ := hm
    cases eq : parse dg ct.2 e.1 with
    | none => simp [eq] at test
    | some z =>
      by_cases hit : ct.1 = enc z e.2
      · have same : z = m := by simpa [eq,hit] using test
        exact (congrArg dec hit).trans ((clean e he z eq).trans same)
      · simp [eq,hit] at test
  unfold answer chooseRow
  generalize scan parse enc dg ct q = l at *
  cases l with
  | nil => simp
  | cons z zs =>
    split
    next h =>
      have eq : Classical.choose h = z :=
        (single _ (Classical.choose_spec h)).symm.trans (single _ List.mem_cons_self)
      rw [eq]
      rfl
    next h => exact False.elim (h ⟨z,List.mem_cons_self⟩)

variable [DecidableEq C] [DecidableEq S] [Fintype M] [Nonempty M]
  [Fintype S] [Nonempty S] [Fintype SS] [Nonempty SS]

theorem stream_quota (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (parse : D → S → Bits → Option M) (pub : Fin u → PK) (fb : Fin u → K)
    (A : OracleComp (Source u D R K SS C S) X)
    (h : Hist u cap (C × S)) (hid : List Bits) (q : Log R) :
    Quota (stream P w dummy parse pub fb A h hid q) (fun i => cap - (h.entries i).length) := by
  induction A using OracleComp.inductionOn generalizing h hid q with
  | pure | failure => exact True.intro
  | query_bind i t f ih =>
    rw [stream_query]
    rcases i with (j | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
    · exact fun _ => ih _ _ _ _
    · exact fun _ => ih _ _ _ _
    · simp only [step]
      split
      · trivial
      exact fun _ => ih _ _ _ _
    · exact fun _ => ih _ _ _ _
    · simp only [step]
      split
      next room =>
        simp only [Quota]
        intro m s dg
        split
        · trivial
        refine ⟨Nat.sub_pos_of_lt room, fun c z => ?_⟩
        have eq : (fun j => if j = t then cap - (h.entries j).length - 1
            else cap - (h.entries j).length) =
            (fun j => cap - ((h.record t (c,s) room).entries j).length) := by
          funext j
          by_cases he : j = t
          · subst j; simp [Nat.sub_sub]
          · simp [he]
        rw [eq]
        exact ih _ _ _ _
      · trivial
    · obtain ⟨j,ct⟩ := t
      simp only [step]
      split
      · exact ih _ _ _ _
      intro dg
      dsimp only
      split
      · exact fun _ _ => ih _ _ _ _
      exact fun _ => ih _ _ _ _

theorem program_quota [Fintype K] [Nonempty K]
    (P : ExplicitPKE PK SK C M R) (w : Wire PK C M S D K K)
    (dummy : M) (u cap : ℕ) (A : Attack u PK D R K SS C S)
    (parse : D → S → Bits → Option M) (pub : Fin u → PK) :
    Quota (program P w dummy u cap A parse pub) (fun _ => cap) := by
  intro fb
  simpa only [Hist.empty,List.length_nil,Nat.sub_zero] using
    stream_quota P w dummy parse pub fb (A pub) (Hist.empty : Hist u cap (C × S)) [] []

end
end Frodo.Security.Figure5Matching.Resources.Lazy
