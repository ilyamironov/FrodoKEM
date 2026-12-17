import SecurityProofs.Quantum.GHS5.CPA
import SecurityProofs.Quantum.GHS5.FailureSearch
import SecurityProofs.Quantum.GHS5.ValidPlan
import SecurityProofs.Quantum.GHS5.FailureMean

/-! A Figure 5 interface for the GHS25 decapsulation comparison.
D indexes public key digests. P encrypts by looking up a registered
public key by digest. R holds encryption seeds and K prekeys and keys.
The matrix generator, digest oracle, expansion and F are fixed in this hop.
Public access to the fixed digest table can be included in local gates.
Refusing a local replay returns none. A legal rejection returns some key.
-/
namespace Frodo.Security.SeedOnly
open GHS5 QuantumDecapInstrument QuantumPuncture QuantumDecapInstrument.Sequence
open Figure5MixtureSecurity SHAKEMatrix
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 165000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 3000

variable {X D M S R C K SK Z : Type} {u c : ℕ}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)]

/-- The pair oracle is the product of two tables at each address. -/
def join (G : X → R) (k : X → K) := fun x => (G x, k x)

def splitEquiv (X R K : Type) : (X → R × K) ≃ ((X → R) × (X → K)) where
  toFun f := (fun x => (f x).1, fun x => (f x).2)
  invFun p := join p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_average [DecidableEq X] [Fintype X] [Fintype K] (score : (X → R × K) → ℝ) :
    (∑ f, score f) / Fintype.card (X → R × K) =
      (∑ k : X → K, (∑ g : X → R, score (join g k)) / Fintype.card (X → R)) /
        Fintype.card (X → K) := by
  rw [← Equiv.sum_comp (splitEquiv X R K).symm score,
      Fintype.card_congr (splitEquiv X R K), Fintype.card_prod, Fintype.sum_prod_type,
      Finset.sum_comm, ← Finset.sum_div, div_div, Nat.cast_mul]
  rfl

/-- A single seed port with the prekey function fixed. This works for
arbitrary controlled permutations, including XOR on both output registers. -/
def seedPort (k : X → K) (p : Port X (R × K) Z) : Port X R Z where
  address := p.address
  write r := {
    toFun := fun z => p.write (r,k (p.address z)) z
    invFun := fun z => (p.write (r,k (p.address z))).symm z
    left_inv := by intro z; simp [p.fixed]
    right_inv := by
      intro z
      have e (y : R × K) : p.address ((p.write y).symm z) = p.address z := by
        simpa using (p.fixed y ((p.write y).symm z)).symm
      simp [e] }
  fixed := by intro r z; exact p.fixed _ _

theorem seedPort_exact (k : X → K) (p : Port X (R × K) Z) (G : X → R) :
    fixedQuery (seedPort k p) G = fixedQuery p (join G k) := rfl

abbrev Addr (D M S : Type) := D × M × S
abbrev Last (C S K : Type) := C × S × K

structure Tables (u : ℕ) (D M S C K : Type) where
  pre : Addr D M S → K
  final : Last C S K → K
  fallback : Fin u → K

def Tables.hash (t : Tables u D M S C K) : GHS5.Hash D M C S K :=
  fun (p,m,ct,s) => t.final (ct,s,t.pre (p,m,s))

inductive Code (u c : ℕ) (D M S R C K Z : Type) [Fintype Z] where
  | done (E : Finset Z)
  | gate (U : Unitary Z) (next : Code u c D M S R C K Z)
  | pair (p : Port (Addr D M S) (R × K) Z) (next : Code u c D M S R C K Z)
  | final (p : Port (Last C S K) K Z) (next : Code u c D M S R C K Z)
  | observe (l : Z → Z) (next : Z → Code u c D M S R C K Z)
  | challenge (j : Slot u c) (next : C × S × K → Code u c D M S R C K Z)
  | decap (i : Fin u) (ct : C) (s : S) (next : Option K → Code u c D M S R C K Z)

local notation "Prog" => Code u c D M S R C K Z

def Bounded : Prog → Finset (Slot u c) → ℕ → ℕ → ℕ → Prop
  | .done _, _, _, _, _ => True
  | .gate _ a, l, g, f, d => Bounded a l g f d
  | .pair _ a, l, g, f, d => 0 < g ∧ Bounded a l (g-1) f d
  | .final _ a, l, g, f, d => 0 < f ∧ Bounded a l g (f-1) d
  | .observe _ a, l, g, f, d => ∀ o, Bounded (a o) l g f d
  | .challenge j a, l, g, f, d => j ∈ l ∧ ∀ o, Bounded (a o) (l.erase j) g f d
  | .decap _ _ _ a, l, g, f, d => 0 < d ∧ ∀ o, Bounded (a o) l g f (d-1)

variable (T : Tables u D M S C K) (pk : Fin u → D)

/-- Resolve a forbidden call locally. A miss on a legal call evaluates
F on the *same* complete ciphertext as the one supplied by the caller. -/
def lower : Prog → History u C S → Plan u c D M R C S K Z
  | .done E, _ => .done E
  | .gate U a, l => .gate U (lower a l)
  | .pair p a, l => .readG (seedPort T.pre p) (lower a l)
  | .final p a, l => .gate (fixedQuery p T.final) (lower a l)
  | .observe L a, l => .observe L fun o => lower (a o) l
  | .challenge j a, l => .challenge j fun o => lower (a o) ((j.1,o.1,o.2.1)::l)
  | .decap i ct s a, l =>
    if Plan.forbidden false pk l i ct s then lower (a none) l else
      .decap i ct s fun o => lower (a (some (o.getD (T.final (ct,s,T.fallback i))))) l

theorem lower_bounded (a : Prog) (l : History u C S) (slots : Finset (Slot u c))
    (g f d : ℕ) (cap : Bounded a slots g f d) (D' : ℕ) (room : d ≤ D') :
    (lower T pk a l).Bounded slots g 0 D' := by
  induction a generalizing l slots g f d D' with
  | done => trivial
  | gate _ _ ih => exact ih l slots g f d cap D' room
  | pair _ _ ih => exact ⟨cap.1,ih l slots (g-1) f d cap.2 D' room⟩
  | final _ _ ih => exact ih l slots g (f-1) d cap.2 D' room
  | observe _ _ ih => exact fun o => ih o l slots g f d (cap o) D' room
  | challenge j _ ih =>
    exact ⟨cap.1,fun o => ih o _ (slots.erase j) g f d (cap.2 o) D' room⟩
  | decap i ct s a ih =>
    obtain ⟨pos,next⟩ := cap
    rw [lower]
    split
    · exact ih none l slots g f (d-1) (next none) D' (by omega)
    · exact ⟨by omega,fun o => ih _ l slots g f (d-1) (next _) (D'-1) (by omega)⟩

variable (P : STU.Base D SK C M R) (sk : Fin u → SK)
    (salt : Slot u c → S) (m : Slot u c → M) (dummy : Slot u c → K) (b : Bool)

/-- One ordinary G₂ function serves public queries, challenges and decapsulation. -/
def reply (F : Last C S K → K) (fallback : K) (p : D) (skey : SK)
    (ct : C) (s : S) (G₂ : Addr D M S → R × K) : K :=
  let suffix := match P.dec skey ct with
    | none => fallback
    | some msg =>
      let ans := G₂ (p,msg,s)
      if P.enc p msg ans.1 = ct then ans.2 else fallback
  F (ct,s,suffix)

def direct (G₂ : Addr D M S → R × K) : Prog → History u C S → State Z → ℝ
  | .done E, _, ψ => QROM.acceptMass E ψ
  | .gate U a, l, ψ => direct G₂ a l (U ψ)
  | .pair p a, l, ψ => direct G₂ a l (fixedQuery p G₂ ψ)
  | .final p a, l, ψ => direct G₂ a l (fixedQuery p T.final ψ)
  | .observe L a, l, ψ => ∑ o, direct G₂ (a o) l (MeasNoRecord.project L ψ o)
  | .challenge j a, l, ψ =>
    let ans := G₂ (pk j.1,m j,salt j)
    let ct := P.enc (pk j.1) (m j) ans.1
    let k := if b then T.final (ct,salt j,ans.2) else dummy j
    direct G₂ (a (ct,salt j,k)) ((j.1,ct,salt j)::l) ψ
  | .decap i ct s a, l, ψ =>
    if Plan.forbidden false pk l i ct s then direct G₂ (a none) l ψ else
      direct G₂ (a (some (reply P T.final (T.fallback i) (pk i) (sk i) ct s G₂))) l ψ

theorem reply_exact (i : Fin u) (ct : C) (s : S) (z : R) (G : Addr D M S → R) :
    let r := request P (pk i) (sk i) ct s z
    (Plan.outcome T.hash (pk i) ct s (r.answer (r.pred (some (G r.x))))).getD
      (T.final (ct,s,T.fallback i)) =
    reply P T.final (T.fallback i) (pk i) (sk i) ct s (join G T.pre) := by
  intro r
  unfold r
  rw [decrypt_eq]
  cases h : P.dec (sk i) ct with
  | none => simp [Plan.outcome,reply,h]
  | some msg =>
    by_cases matchCt : P.enc (pk i) msg (G (pk i,msg,s)) = ct <;>
      simp [reply,h,join,Plan.outcome,Tables.hash,matchCt]

/-- No independence or collision assumption on the derived final-key function. -/
theorem direct_eq (z : R) (G : Addr D M S → R) (a : Prog) (l : History u C S) (ψ : State Z) :
    Tree.ordinary G ((lower T pk a l).compile P pk sk z salt (T.hash,m,dummy) b false l) ψ =
      direct T pk P sk salt m dummy b (join G T.pre) a l ψ := by
  induction a generalizing l ψ with
  | done E => rfl
  | gate _ _ ih | final _ _ ih =>
    simp only [lower,Plan.compile,Tree.ordinary_gate,direct,ih]
  | pair p a ih =>
    simp only [lower,Plan.compile,Tree.ordinary_read,direct,seedPort_exact,ih]
  | observe _ _ ih =>
    simp only [lower,Plan.compile,Tree.ordinary_observe,direct,ih]
  | challenge j a ih =>
    simp only [lower,Plan.compile,Tree.ordinary_draw,direct,ih,join,Tables.hash]
  | decap i ct s a ih =>
    rw [lower,direct]
    split
    · exact ih none l ψ
    next allow =>
      rw [Plan.compile, ite_eq_right allow, Tree.ordinary_decap, reply_exact]
      exact ih _ l ψ

def simulator (enc : D → M → R → C) (z : R) (a : Prog) (ψ : State Z) :=
  CPA.run enc pk z salt (T.hash,m,dummy) b ((lower T pk a []).toCPA pk []) (uniformTable ψ)

/-- Use the address order for the finite function table, as in Tree.plain. -/
def randomSeedMean {X : Type} [LinearOrder X] [Fintype X] (score : (X → R) → ℝ) :=
  mean (flat (X → R)) score

/-- Pointwise in all auxiliary functions, candidate messages, fallback keys,
salt tape and challenge bit. Only public G₂ accesses enter the leading
failure term. The simulator needs no secret decryption key. -/
theorem decapsulation (ks : Keys u D SK) (inj : Function.Injective (pub ks))
    (z : R) (a : Prog) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (g f d : ℕ) (cap : Bounded a Finset.univ g f d)
    (δ ε : ℝ) (nn : 0 ≤ δ) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (spread : ∀ i, Spread P (pub ks i) ε)
    (rate : ∀ x : Addr D M S,
      ((failureSet P (pub ks) (sec ks) x).card : ℝ) / Fintype.card R ≤ δ) :
    |(randomSeedMean (X := D × M × S) fun G =>
       direct T (pub ks) P (sec ks) salt m dummy b (join G T.pre) a [] ψ)
      - simulator T (pub ks) salt m dummy b P.enc z a ψ| ≤
    failurePrice g d δ ε (peak salt) + jointPrice ε g d (peak salt) := by
  let A := lower T (pub ks) a []
  have cap' : A.Bounded Finset.univ g 0 d :=
    lower_bounded T (pub ks) a [] _ g f d cap d le_rfl
  let tape : Tape u c D M C S K := (T.hash,m,dummy)
  let tree := A.compile P (pub ks) (sec ks) z salt tape b true []
  have bd := Plan.budget P (pub ks) (sec ks) z salt tape b A [] _ g 0 d cap' spread
  have va := Plan.valid P (pub ks) (sec ks) z salt tape b A g 0 d cap' spread
  have err := Tree.search_uniform _ δ ε nn lo rate _ _ g d va ψ unit
  have main := joint_fixed (fun x : Addr D M S => x.2.2) ε lo hi salt tree g d bd ψ unit
  have eq : tree.plain ψ = (randomSeedMean (X := D × M × S) fun G =>
      direct T (pub ks) P (sec ks) salt m dummy b (join G T.pre) a [] ψ) := by
    have eq' (G : Addr D M S → R) :
        Tree.ordinary G tree ψ =
          direct T (pub ks) P (sec ks) salt m dummy b (join G T.pre) a [] ψ := by
      unfold tree
      rw [← Plan.key_rule P (pub ks) (sec ks) inj z salt tape b A []]
      exact direct_eq T (pub ks) P (sec ks) salt m dummy b z G a [] ψ
    simp only [Tree.plain,randomSeedMean,eq']
  rw [← eq]
  unfold simulator
  rw [Plan.toCPA_eq P (pub ks) (sec ks)]
  exact main.trans (add_le_add err le_rfl)

end
end Frodo.Security.SeedOnly
