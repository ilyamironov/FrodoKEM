import UniformCCA

/-!
# Dependence of a compiled test on the public setup

The builder in Corresponds has no setup index. Its inputs consist of the
public challenge data, the tapes and the shared expansion table. Hence
any two setup indices must give the same conditional output law on fixed
inputs. This statement concerns the test itself. The distribution of the
public inputs may still vary with the setup.
-/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Rewind Wire
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxHeartbeats 360000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} [LinearOrder (Derive p)]

section
variable {u c n : ℕ} [NeZero u] [NeZero c] {K W : Type} [Fintype K] [Fintype W]
  {build : PublicData p u c → Assembly.Script p K}
  {A : Table p → Parallel.Strategy p W n u} {D Q d : ℕ}
  {fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q d}
  {left right : Ietf.Primitives}

/-- Assembly.assembled uses Linked.win at each fixed input. Shared.test_eq
extends this agreement to the complete PMFs in all amplification modes. -/
theorem Refines.test_eq (hl : Refines build left A D Q d fit)
    (hr : Refines build right A D Q d fit) :
    publicTest left A c D Q d fit = publicTest right A c D Q d fit := by
  have e₁ := Shared.test_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ hl.parts)
  have e₂ := Shared.test_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ hr.parts)
  exact e₁.symm.trans e₂

/-- At the extensional monitor interface this condition is sufficient
once the same monitor implements one reference setup. This equivalence
does not infer the separate column obligations of Refines. -/
theorem common_implements_iff {I X : Type} [Fintype I]
    (B : Shared.Input p u c → Shared.Monitor p I)
    (base : X → Ietf.Primitives) (x₀ : X) :
    (∀ x, Shared.Implements B (base x) A D Q d fit) ↔
      Shared.Implements B (base x₀) A D Q d fit ∧
      ∀ x, publicTest (base x) A c D Q d fit = publicTest (base x₀) A c D Q d fit := by
  constructor
  · intro all
    exact ⟨all x₀,fun x =>
      (Shared.test_eq _ _ _ _ _ _ _ (all x)).symm.trans
        (Shared.test_eq _ _ _ _ _ _ _ (all x₀))⟩
  · rintro ⟨anchor,same⟩ x v s aux body m
    rw [same x]
    exact anchor v s aux body m

/-- Supplying a setup descriptor to the builder confines the restriction
to pairs of setups that the descriptor leaves indistinguishable. -/
theorem Refines.same_descriptor {X Y : Type} (base : X → Ietf.Primitives)
    (descriptor : X → Y) (builder : Y → PublicData p u c → Assembly.Script p K)
    (ok : ∀ x, Refines (builder (descriptor x)) (base x) A D Q d fit)
    (x y : X) (same : descriptor x = descriptor y) :
    publicTest (base x) A c D Q d fit = publicTest (base y) A c D Q d fit := by
  have hx := ok x
  rw [same] at hx
  exact hx.test_eq (ok y)

omit [LinearOrder (Derive p)] in
private theorem same_encrypt (T : Table p)
    (same : ∀ seed, Ietf.Gen p left seed = Ietf.Gen p right seed) :
    (pke p (primitives p left T)).encrypt = (pke p (primitives p right T)).encrypt := by
  funext pk m r
  have align (k : ℕ) (h : k = 2*Fintype.card (AdaptiveNoise.slots p.n .enc)) :
      (primitives p left T).shake p.xof (0x96 :: Ietf.octets r) k =
      (primitives p right T).shake p.xof (0x96 :: Ietf.octets r) k := by
    subst k
    exact (shake_row p left T .enc r).trans (shake_row p right T .enc r).symm
  have len : 2*(2*(8*p.n)+64) = 2*Fintype.card (AdaptiveNoise.slots p.n .enc) := by
    rw [(AdaptiveNoise.slot_counts p.n).2]
    ring
  change Algebraic.encrypt (AlgebraicIetf.ops p (primitives p left T)) pk m r =
    Algebraic.encrypt (AlgebraicIetf.ops p (primitives p right T)) pk m r
  simp only [Algebraic.encrypt, AlgebraicIetf.ops, AlgebraicIetf.encNoise,
    Figure5Expansion.matrix p left T pk.seedA, Figure5Expansion.matrix p right T pk.seedA,
    same pk.seedA, align _ len]

/-- At fixed T the tagged row supplies all encryption randomness. Equality
of matrix generation on every seed therefore transports the actual column
proof, even if the primitive records differ elsewhere. -/
theorem Refines.of_gen (h : Refines build left A D Q d fit)
    (same : ∀ seed, Ietf.Gen p left seed = Ietf.Gen p right seed) :
    Refines build right A D Q d fit := by
  intro v s aux body m
  have hv := h v s aux body m
  simp only [same_encrypt (p:=p) _ same] at hv
  exact hv

end

variable {users caps work wires : ℕ → ℕ}
  {a : Source.Family p users work} {b : Schedule p users caps wires}
  {X : Type} {base : X → Ietf.Primitives}
  {n : ℕ} [NeZero (users n)] [NeZero (caps n)]

/-- The conditional test appearing in the public reduction, before
drawing keys or challenge ciphertexts. -/
def setupTest (a : Source.Family p users work) (caps : ℕ → ℕ) (n : ℕ)
    [NeZero (users n)] [NeZero (caps n)] (h : Ietf.Primitives) :=
  publicTest h (a.strategy n) (caps n) (a.uniform.time n)
    (a.uniform.time n) (a.uniform.time n) (a.fit n)

/-- When the matrix oracle is fixed, it suffices to check one reference
setup even if the rest of the primitive interface varies. -/
theorem Corresponds.gen_iff (x₀ : X)
    (same : ∀ x seed, Ietf.Gen p (base x₀) seed = Ietf.Gen p (base x) seed) :
    Corresponds a b base n ↔
      Refines (b.build n) (base x₀) (a.strategy n) (a.uniform.time n)
        (a.uniform.time n) (a.uniform.time n) (a.fit n) :=
  ⟨fun h => h x₀,fun h x => h.of_gen (same x)⟩

/-- For AES profiles the untagged SHAKE implementation can vary freely. -/
theorem Corresponds.aes_iff (x₀ : X) (ha : p.generator = .aes)
    (same : ∀ x, (base x₀).aes128 = (base x).aes128) :
    Corresponds a b base n ↔
      Refines (b.build n) (base x₀) (a.strategy n) (a.uniform.time n)
        (a.uniform.time n) (a.uniform.time n) (a.fit n) := by
  apply Corresponds.gen_iff
  intro x seed
  simp only [Ietf.Gen, Ietf.genTable, ha, same x]

/-- For SHAKE profiles only the matrix-row requests need agree. -/
theorem Corresponds.shake_iff (x₀ : X) (hs : p.generator = .shake)
    (same : ∀ (x : X) (seed : Ietf.Bytes 16) (i : Fin p.n),
      (base x₀).shake .shake128 (Ietf.le16 i.val ++ Ietf.octets seed) (2*p.n) =
      (base x).shake .shake128 (Ietf.le16 i.val ++ Ietf.octets seed) (2*p.n)) :
    Corresponds a b base n ↔
      Refines (b.build n) (base x₀) (a.strategy n) (a.uniform.time n)
        (a.uniform.time n) (a.uniform.time n) (a.fit n) := by
  apply Corresponds.gen_iff
  intro x seed
  simp only [Ietf.Gen, Ietf.genTable, hs, same x seed]

theorem Corresponds.test_eq (ok : Corresponds a b base n) (x y : X) :
    setupTest a caps n (base x) = setupTest a caps n (base y) :=
  (ok x).test_eq (ok y)

local notation "J" => GHS5.Slot (users n) (caps n)

/-- The input vector is unrestricted, including public keys with zero
probability for one of the two setups. -/
theorem Corresponds.win (ok : Corresponds a b base n) (x y : X) (v : J → Rich p)
    (s : J → Salt p) (aux : Shared.Coins p (users n) (caps n))
    (body : J → Body p) (m : J → Field p) (mode : Public.Mode) :
    Hybrid.win (setupTest a caps n (base x) v s aux body m mode) =
    Hybrid.win (setupTest a caps n (base y) v s aux body m mode) := by
  rw [ok.test_eq x y]

/-- Explicitly fix the shared table and the complete input received by
the interpreter. The digest oracle, salts, coins, keys, fallback strings,
ciphertexts and candidates all belong to this input. -/
theorem Corresponds.at_input (ok : Corresponds a b base n) (x : X)
    (T : Table p) (z : Shared.Input p (users n) (caps n)) (mode : Public.Mode) :
    setupTest a caps n (base x) (fun j => (z.keys j.1,T,z.digest,z.fallback j.1))
      z.salt z.aux z.body z.candidate mode =
    (fullMachine (Assembly.emit (b.build n) (probes a n)) z).output T mode := by
  have e := Shared.test_eq _ _ _ _ _ _ _ (Assembly.assembled _ _ _ _ _ _ _ (ok x).parts)
  unfold setupTest
  rw [← e]
  rfl

/-- A single differing conditional observation rules out every common
schedule regardless of the wire and time budgets. -/
theorem no_common_schedule (x y : X) (v : J → Rich p)
    (s : J → Salt p) (aux : Shared.Coins p (users n) (caps n))
    (body : J → Body p) (m : J → Field p) (mode : Public.Mode)
    (gap : Hybrid.win (setupTest a caps n (base x) v s aux body m mode) ≠
      Hybrid.win (setupTest a caps n (base y) v s aux body m mode)) :
    ∀ (width : ℕ → ℕ) (schedule : Schedule p users caps width),
      ¬ Corresponds a schedule base n :=
  fun _ _ ok => gap (ok.win x y v s aux body m mode)

end
end Frodo.Security.SeedOnly.UniformGate
