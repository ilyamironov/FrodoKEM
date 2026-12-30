import SeedOnly
import SecurityProofs.Quantum.Figure5.MeasuredMultiParallel

/-! Connect the seed-only comparison with the library's Figure 5 interpreter.
Fix the public setup and the private challenge tape. The lookup table uses
the public keys only. Its values off the honest digest list do not matter. -/
namespace Frodo.Security.SeedOnly.Wire
open Frodo Figure5Profile Figure5QuantumCPA QuantumPuncture
open QuantumDecapInstrument.Sequence Figure5MeasuredMulti
open Frodo.KEM (Profile)
open Games
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000

variable {p : Profile} {u c : ℕ} {Z : Type} [Fintype Z]

abbrev Machine (p : Profile) (u c : ℕ) (Z : Type) [Fintype Z] :=
  Code u c (Field p) (Field p) (Salt p) (Seed p) (Body p) (Field p) Z

/-- Insert slots in issue order. The compiler needs only the digest oracle
and the per-user history of public ciphertexts. -/
def emit (G : G₁ p) : Program p Z u → History p u c → Machine p u c Z
  | .done e, _ => .done e
  | .abort, _ => .done ∅
  | .gate U t, h => .gate U (emit G t h)
  | .g1 r t, h => .gate (fixedQuery r G) (emit G t h)
  | .g2 r t, h => .pair r (emit G t h)
  | .finalHash r t, h => .final r (emit G t h)
  | .observe L t, h => .observe L fun o => emit G (t o) h
  | .challenge i t, h =>
    if room : (h.entries i).length < c then
      .challenge (i,⟨(h.entries i).length,room⟩) fun o =>
        emit G (t ((o.1,o.2.1),o.2.2)) (h.record i (o.1,o.2.1) room)
    else .done ∅
  | .decap i ct t, h => .decap i ct.1 ct.2 fun o => emit G (t o) h

def digest (cfg : Config p u c) (i : Fin u) := cfg.g (cfg.keys i).1
def secKey (cfg : Config p u c) (i : Fin u) := (cfg.keys i).2.1
def tabs (cfg : Config p u c) (k : Derive p → Field p) :
    SeedOnly.Tables u (Field p) (Field p) (Salt p) (Body p) (Field p) :=
  ⟨k,cfg.f,fun i => (cfg.keys i).2.2⟩
def salts (cfg : Config p u c) (j : GHS5.Slot u c) := (cfg.tape j.1 j.2).2.1
def messages (cfg : Config p u c) (j : GHS5.Slot u c) := (cfg.tape j.1 j.2).1
def randomKeys (cfg : Config p u c) (j : GHS5.Slot u c) := (cfg.tape j.1 j.2).2.2

variable [NeZero u] (pr : Ietf.Primitives) (cfg : Config p u c)

/-- Choose the first matching user in public order, with zero as the
default off the image. This rule is shared by both the tester and the
selector even when different public keys have the same digest. -/
def digestOwner (p : Profile) (f : Fin u → Field p) (d : Field p) : Fin u :=
  (List.finRange u).foldr (fun i old => if f i = d then i else old) 0

theorem digestOwner_unique (f : Fin u → Field p) (h : Function.Injective f)
    (i : Fin u) : digestOwner p f (f i) = i := by
  have aux (xs : List (Fin u)) (hx : i ∈ xs) :
      xs.foldr (fun j old => if f j = f i then j else old) (0 : Fin u) = i := by
    induction xs with
    | nil => simp at hx
    | cons j xs ih =>
      by_cases e : j = i
      · simp [e]
      · rw [List.foldr_cons,ite_eq_right (mt (@h j i) e)]
        exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm e))
  exact aux _ (by simp)

def registered : STU.Base (Field p) (Figure5ChallengeFirstNoF.Secret p)
    (Body p) (Field p) (Seed p) where
  keygen := do
    let keys ← (pke p pr).keygen
    return (cfg.g keys.1,keys.2)
  encrypt x := (pke p pr).encrypt (cfg.keys (digestOwner p (digest cfg) x)).1
  decrypt sk ct := some ((pke p pr).decrypt sk ct)

theorem registered_enc (inj : Function.Injective (digest cfg)) (i : Fin u) :
    (registered pr cfg).enc (digest cfg i) = (pke p pr).encrypt (cfg.keys i).1 := by
  change (pke p pr).encrypt (cfg.keys (digestOwner p (digest cfg) (digest cfg i))).1 = _
  rw [digestOwner_unique _ inj i]

theorem reply_dec (inj : Function.Injective (digest cfg)) (G₂ : G₂ p)
    (i : Fin u) (ct : Figure5MeasuredCCA.Cipher p) :
    reply (registered pr cfg) cfg.f (cfg.keys i).2.2 (digest cfg i)
      (secKey cfg i) ct.1 ct.2 G₂ =
    Figure5ChallengeFirstNoF.dec pr (cfg.keys i) cfg.g G₂ cfg.f ct := by
  let m := (pke p pr).decrypt (secKey cfg i) ct.1
  have de : (registered pr cfg).dec (secKey cfg i) ct.1 = some m := rfl
  unfold reply Figure5ChallengeFirstNoF.dec
  simp only [de,registered_enc pr cfg inj]
  simp only [m,secKey,digest]
  have flip {A B C : Type} (x y : A) [Decidable (x=y)] [Decidable (y=x)]
      (a b : B) (f : B → C) :
      f (if x=y then a else b) = (if y=x then f a else f b) := by
    by_cases h : x=y
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  exact @flip _ _ _ _ _ _ _ _ _ (fun z => cfg.f (ct.1,ct.2,z))

def Tracks (h : History p u c) (l : GHS5.History u (Body p) (Salt p)) : Prop :=
  ∀ i ct, ct ∈ h.entries i ↔ (i,ct) ∈ l

theorem record_tracks {h : History p u c} {l : GHS5.History u (Body p) (Salt p)}
    (ok : Tracks h l) (i : Fin u) (ct : Figure5MeasuredCCA.Cipher p)
    (room : (h.entries i).length < c) : Tracks (h.record i ct room) ((i,ct)::l) := by
  intro j x
  by_cases e : j = i
  · subst j
    simp [ok i]
  · simp [Hist.record,e,ok j]

theorem same (inj : Function.Injective (digest cfg)) (k : Derive p → Field p)
    (h₂ : G₂ p) (b : Bool) (a : Program p Z u)
    (h : History p u c) (l : GHS5.History u (Body p) (Salt p))
    (ok : Tracks h l) (ψ : State Z) :
    SeedOnly.direct (tabs cfg k) (digest cfg) (registered pr cfg) (secKey cfg)
      (salts cfg) (messages cfg) (randomKeys cfg) b h₂ (emit cfg.g a h) l ψ =
      Figure5MeasuredMulti.direct pr cfg b h₂ a h ψ := by
  induction a generalizing h l ψ with
  | done => rfl
  | abort => simp [emit,SeedOnly.direct,Figure5MeasuredMulti.direct,QROM.acceptMass]
  | gate U t ih | g1 U t ih | g2 U t ih | finalHash U t ih => exact ih h l ok _
  | observe L t ih =>
    rw [emit,SeedOnly.direct,Figure5MeasuredMulti.direct]
    exact Finset.sum_congr rfl fun o _ => ih o h l ok _
  | challenge i t ih =>
    rw [emit,Figure5MeasuredMulti.direct]
    split
    next room =>
      rw [SeedOnly.direct,registered_enc pr cfg inj]
      exact ih _ _ _ (record_tracks ok i _ room) ψ
    · simp [SeedOnly.direct,QROM.acceptMass]
  | decap i ct t ih =>
    have e : GHS5.Plan.forbidden false (digest cfg) l i ct.1 ct.2 ↔ ct ∈ h.entries i := by
      simp [GHS5.Plan.forbidden,ok i]
    rw [emit,SeedOnly.direct,Figure5MeasuredMulti.direct,e]
    split
    · exact ih _ h l ok ψ
    · unfold tabs
      dsimp only
      rw [reply_dec pr cfg inj]
      exact ih _ h l ok ψ

end
end Frodo.Security.SeedOnly.Wire
