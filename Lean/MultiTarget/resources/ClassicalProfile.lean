import ClassicalBridge
import SecurityProofs.Figure5.WeightIdeal

/-! Meter the concrete FrodoKEM profile and its byte parser. -/
namespace Frodo.Security.Figure5Matching.Resources
open Games OracleComp Figure5Profile Figure5Expansion
open Figure5CrossReject (publicG₂ decapsCost)
open USimulation (Within)
open Frodo.KEM (Profile)
open Frodo.Ietf (Primitives)
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

/-- The coefficients used in the classical report. The request and
cover coefficients are independent of each other. -/
theorem time_coefficients (p : Prices) (b : Limits) :
    let n := b.slots
    let g := b.reads
    let d := b.decaps
    let a := b.steps
    p.time b = p.sourceTime + p.setupTime + (1+a) * p.dispatch +
      b.cover * p.tapeCellTime + b.users * p.fallbackTime +
      a * p.draw + n * p.challengeDraw + (n+d) * p.makeRow + n * p.leftRight +
      n * (n+2*g) * p.compareRow + (a+d+g+d*g) * p.lookup +
      (a+n+g+d*g) * p.append + d*g * p.parse + d*g * p.encrypt +
      (d*b.cap+d*g) * p.compareCipher + d * p.tie := by
  dsimp only [Prices.time, Prices.fixed, Prices.controlTime, Prices.controller, Prices.replay,
    Prices.remaining, Prices.issueTime, Prices.readTime, Prices.decTime, Prices.perCandidate]
  ring

theorem space_coefficients (p : Prices) (b : Limits) :
    p.space b = p.sourceSpace + p.setupSpace + p.scratch + b.cover * p.tapeCellSpace +
      b.users * p.fallbackSpace + b.slots * p.cipherSpace +
      (b.slots+b.reads) * p.rowSpace + b.reads * p.messageSpace := by
  dsimp only [Prices.space, Prices.staticSpace, Prices.logs]
  ring

def profileScript (p : Profile) (u cap : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) (b : Finset Bits) (x : Setup p)
    (prices : Prices) (g d steps : ℕ) (pub : Fin u → Pub p) :=
  eventScript (pke p (model p family x)) (wire p) (Vector.replicate p.secBytes 0 : Field p)
    u cap (A x) b (parseRow p) prices g d steps pub

theorem profile_resources (p : Profile) (u cap : ℕ) (family : SeedMap → Primitives)
    (A : Setup p → Attacker p u) (b : Finset Bits) (x : Setup p)
    (prices : Prices) (g d steps : ℕ)
    (hg : ∀ pub, Within publicG₂ (A x pub) g)
    (hd : ∀ pub, Within decapsCost (A x pub) d)
    (hs : ∀ pub, Within (fun _ => 1) (A x pub) steps)
    (pub : Fin u → Pub p) :
    let code := profileScript p u cap family A b x prices g d steps pub
    let lim := limits u cap g d steps b
    erase cpa code = profileTest p u cap family A b x pub ∧
      Within (requestFee prices cap) (A x pub) (prices.controlTime cap steps d) ∧
      Safe code (prices.time lim) (prices.space lim) (u*cap) (d*g) :=
  event_resources (pke p (model p family x)) (wire p) (Vector.replicate p.secBytes 0 : Field p)
    u cap (A x) b (parseRow p) (parseRow_ok p) prices g d steps hg hd hs pub

/-- The uniform draw in eventScript has this many equally likely outcomes.
All four columns and all u fallback words contribute to the exponent. -/
theorem tape_size (p : Profile) (std : p.variant = .standard) (u : ℕ) (b : Finset Bits) :
    Fintype.card (Tape u b (Field p) (Seed p) (Field p) (Field p)) =
      (2 : ℕ)^(8*p.secBytes*(u + 5*b.card)) := by
  have seedBits : 8*p.seedSEBytes = 8*p.secBytes*2 := by
    simp only [Profile.seedSEBytes, std]
    omega
  have seedSize : Fintype.card (Seed p) = 2^(8*p.secBytes*2) := by
    rw [← seedBits]
    exact Figure5ExpansionAtom.byte_card _
  simp only [Tape, Fintype.card_prod, Fintype.card_fun, keyspace, seedSize,
    Fintype.card_fin, Fintype.card_coe, ← pow_mul, ← pow_add]
  congr 1
  ring

attribute [local instance] bytesSampler keyFintype secretFintype finiteBody
open private rows from SecurityProofs.Figure5.MatchingCCA

open Figure5Game (Source)

abbrev Requests (p : Profile) (u : ℕ) :=
  Source u (Field p) (Seed p) (Field p) (Field p) (Body p) (Salt p)

@[instance_reducible] private def rangeFinite (p : Profile) (u : ℕ) (i : (ℕ ⊕ HashIndex) ⊕ (Unit ⊕ Unit)) :
    Fintype ((Requests p u).range i) := by
  rcases i with (n | (⟨⟩ | ⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
  · exact inferInstanceAs (Fintype (Fin (n+1)))
  · exact inferInstanceAs (Fintype (Field p))
  · exact inferInstanceAs (Fintype (Seed p × Field p))
  · exact inferInstanceAs (Fintype (Field p))
  · exact inferInstanceAs (Fintype ((Body p × Salt p) × Field p))
  · exact inferInstanceAs (Fintype (Option (Field p)))

/-- Count all source requests on the longest path through the tree. -/
def requestDepth (p : Profile) (u : ℕ) (a : OracleComp (Requests p u) Bool) : ℕ :=
  a.construct' (C := fun _ => ℕ) (fun _ => 0)
    (fun i _ _ k =>
      letI := rangeFinite p u i
      Finset.univ.sup k + 1) 0

theorem requestDepth_bound (p : Profile) (u : ℕ) (a : OracleComp (Requests p u) Bool) :
    Within (fun _ => 1) a (requestDepth p u a) := by
  induction a using OracleComp.inductionOn with
  | pure | failure => trivial
  | query_bind i t f ih =>
    let _ := rangeFinite p u i
    let n := Finset.univ.sup (fun x => requestDepth p u (f x))
    refine ⟨Nat.succ_pos n, fun x => Within.mono (ih x) ?_⟩
    change requestDepth p u (f x) ≤ n + 1 - 1
    rw [Nat.add_sub_cancel]
    exact Finset.le_sup (f := fun y => requestDepth p u (f y)) (Finset.mem_univ x)

def sourceSteps {W : Type} [Fintype W] (p : Profile) (u : ℕ)
    (A : W × Setup p → Attacker p u) : ℕ :=
  Finset.univ.sup fun x => Finset.univ.sup fun pub => requestDepth p u (A x pub)

theorem sourceSteps_bound {W : Type} [Fintype W] (p : Profile) (u : ℕ)
    (A : W × Setup p → Attacker p u) (x : W × Setup p) (pub : Fin u → Pub p) :
    Within (fun _ => 1) (A x pub) (sourceSteps p u A) := by
  apply Within.mono (requestDepth_bound p u (A x pub))
  exact (Finset.le_sup (f := fun pp => requestDepth p u (A x pp)) (Finset.mem_univ pub)).trans
    (Finset.le_sup (f := fun y => Finset.univ.sup fun pp => requestDepth p u (A y pp))
      (Finset.mem_univ x))

theorem cover_floor (p : Profile) (std : p.variant = .standard) (u cap : ℕ)
    (family : SeedMap → Primitives) (A : Setup p → Attacker p u) (b : Finset Bits)
    (cover : unionRows p u cap family A ⊆ b) :
    (2 : ℕ)^(8*p.secBytes*4) ≤ b.card := by
  let x := Classical.choice (inferInstance : Nonempty (Setup p))
  let addr := fun v : Field p × Field p × Salt p =>
    (wire p).digest v.1 ++ (wire p).msg v.2.1 ++ (wire p).salt v.2.2
  have incl : rows (pke p (model p family x)) (wire p) u cap (A x) ⊆ b :=
    Finset.Subset.trans (unionRows_cover p u cap family A x) cover
  have all : Finset.univ.image addr ⊆ b := by
    intro y hy
    apply incl
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hy)
  have big := Finset.card_le_card all
  have inj : Function.Injective addr := Figure5Wire.derivation_address_inj p
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, keyspace] at big
  have saltBits : 8*p.saltBytes = 8*p.secBytes*2 := by simp only [Profile.saltBytes, std]; omega
  suffices (2 : ℕ)^(8*p.secBytes*4) =
      (2 : ℕ)^(8*p.secBytes) * (2^(8*p.secBytes) * Fintype.card (Salt p)) from this.trans_le big
  rw [show Fintype.card (Salt p) = 2^(8*p.saltBytes) from Figure5ExpansionAtom.byte_card _,
        saltBits, ← pow_add, ← pow_add]
  congr 1
  omega

/-- A finite nonuniform implementation of the exact choice in reply.
The index consists of g optional messages, padded on the right. -/
def tieTable {g : ℕ} {M : Type} (z : Fin g → Option M) : Option M :=
  if h : ∃ m, ∃ i, z i = some m then some (Classical.choose h) else none

theorem tieTable_size (M : Type) [Fintype M] (g : ℕ) :
    Fintype.card (Fin g → Option M) = (Fintype.card M + 1)^g := by
  simp

theorem tieTable_correct {D : Type → Type} {M S R C : Type} [DecidableEq C] {u g : ℕ}
    (v : Instance D u M C S R) (s : List Key) (bound : s.length ≤ g) (j : Fin u) (ct : C × S) :
    v.respond s j ct =
      (tieTable (fun i : Fin g => (v.candidates s j ct)[i.val]?)).map
        (fun m => v.row j m ct.2) := by
  have same : (fun m => m ∈ v.candidates s j ct) =
      (fun m => ∃ i : Fin g, (v.candidates s j ct)[i.val]? = some m) := by
    funext m
    apply propext
    rw [List.mem_iff_getElem?]
    constructor
    · rintro ⟨k, hk⟩
      have lt := (List.getElem?_eq_some_iff.mp hk).choose
      exact ⟨⟨k,lt.trans_le ((v.candidates_length s j ct).trans bound)⟩,hk⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hi⟩
  rw [Instance.respond,same]
  unfold Instance.pick tieTable
  split <;> rfl

end
end Frodo.Security.Figure5Matching.Resources
