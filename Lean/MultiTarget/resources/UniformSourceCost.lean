import UniformSourceFit

/-! Costed source certificates for the game's own program constructors.
The external interfaces charge a single call. A challenge or decapsulation
also pays for the user register and a complete fixed-width answer bank. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w : ℕ}

def encoding (p : Profile) (w : ℕ) :
    Wires p w ↪ Bits (frameWidth p+(w+1)) :=
  (view p w).toEmbedding.trans
    (pair (frameCode p) (Function.Embedding.refl (Bits (w+1))))

theorem source_width (p : Profile) (w : ℕ) :
    Rewind.Storage.bits (Wires p w) ≤ frameWidth p + (w+1) := by
  apply Nat.clog_le_of_le_pow
  have h := Fintype.card_le_of_injective _ (encoding p w).injective
  simpa only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using h

theorem latch_exact (p : Profile) : Fintype.card (Position p) = latchWidth p := by
  simp [Position,latchWidth,Fintype.card_sum,Fintype.card_prod]

theorem word_roundtrip {n : ℕ} (x : BitVec n) :
    word (fun i : Fin n => x.getLsbD i) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD,hi]

def fill (ct : Cipher p) : Position p → Bool
  | .inl (i,j,b) => (BitVec.ofFin (ct.1.B' i j)).getLsbD b
  | .inr (.inl (i,j,b)) => (BitVec.ofFin (ct.1.C i j)).getLsbD b
  | .inr (.inr (i,b)) => (ct.2.get i).toBitVec.getLsbD b

theorem ciphertext_roundtrip (ct : Cipher p) : ciphertext (fill ct) = ct := by
  rcases ct with ⟨⟨a,b⟩,s⟩
  simp only [ciphertext,fill,word_roundtrip,BitVec.toFin_ofFin]
  refine Prod.ext rfl ?_
  change Vector.ofFn (fun i => s.get i) = s
  ext i hi
  simp [Vector.get]

theorem challenge_exact (z : Cipher p × Field p) :
    (true :: ((Figure5Wire.fields p).body z.1.1 ++
      (Figure5Wire.field z.1.2 ++ Figure5Wire.field z.2))).length = replyWidth p := by
  simp only [List.length_cons,List.length_append,replyWidth,Figure5Wire.field_length]
  have h : ((Figure5Wire.fields p).body z.1.1).length =
      8*(p.packedBytes 8 p.n + p.packedBytes 8 8) := Figure5Wire.field_length _
  omega

theorem decap_fits (k : Field p) : (true :: Figure5Wire.field k).length ≤ replyWidth p := by
  simp only [List.length_cons,replyWidth,Figure5Wire.field_length]
  omega

def interface (p : Profile) (u : ℕ) := u + 2*replyWidth p + latchWidth p + 1

/-- The work wires, both ports and the largest local scratch allocation.
Classical memory reserves three one-hot wire cursors, a user cursor, a
response bank, a ciphertext latch and a skip bit. -/
def wires (p : Profile) (w u : ℕ) :=
  (frameWidth p + (w+1)) + (frameWidth p+1) +
    (3*(w+1) + u + replyWidth p + latchWidth p + 1)

def cycle (p : Profile) (u : ℕ) := localRate (frameWidth p) + interface p u + 1

/-- All outputs are one-bit readouts and all actions have explicit prices.
The proof carries a local opcode, never an unspecified local-unitary price.
Only the used work wires are charged for the one-bit projective observation. -/
inductive Priced (T : Table p) : ℕ → Act p w u → Prop
  | stop (i : Fin (w+1)) {n} : 1 ≤ n →
      Priced T n (.done (Finset.univ.filter fun z => z.2.2.2 i))
  | gate {a n m} (g : Local (Frame p) (w+1)) :
      g.gates (frameWidth p) + m ≤ n → g.scratch (frameWidth p) ≤ frameWidth p + 1 →
      Priced T m a → Priced T n (.gate (localGate g) a)
  | expand {a n m} : 1 + m ≤ n →
      Priced T m a → Priced T n (.gate ((shared p w).run T) a)
  | transform {a n m} : 1 + m ≤ n →
      Priced T m a → Priced T n (.layer (lane p w) a)
  | observe {n m} (i : Fin (w+1)) {a : Wires p w → Act p w u} : 1 + m ≤ n →
      (∀ z, Priced T m (a z)) →
        Priced T n (.observe (fun z => blank p w (z.2.2.2 i)) a)
  | challenge {j a n m} : interface p u + m ≤ n →
      (∀ r, Priced T m (a r)) → Priced T n (.challenge j a)
  | decap {j ct a n m} : interface p u + m ≤ n →
      (∀ r, Priced T m (a r)) → Priced T n (.decap j ct a)

theorem Scheduled.price {T : Table p} {k : ℕ} {a : Act p w u} (ok : Scheduled T k a)
    {n : ℕ} (h : k * cycle p u + 1 ≤ n) : Priced T n a := by
  induction ok generalizing n with
  | stop i => exact .stop i (by omega)
  | delay _ ih => rw [Nat.succ_mul] at h; exact ih (by omega)
  | @gate k a g _ ih =>
    have hg := g.price (frameWidth p)
    refine .gate g ?_ hg.2.1 (ih le_rfl)
    rw [Nat.succ_mul] at h
    have hb : localRate (frameWidth p) ≤ cycle p u := by unfold cycle; omega
    omega
  | expand _ ih | transform _ ih =>
    first | refine .expand ?_ (ih le_rfl) | refine .transform ?_ (ih le_rfl)
    rw [Nat.succ_mul] at h
    have hb : 1 ≤ cycle p u := by unfold cycle; omega
    omega
  | observe i _ ih =>
    refine .observe i ?_ (fun z => ih z le_rfl)
    rw [Nat.succ_mul] at h
    have hb : 1 ≤ cycle p u := by unfold cycle; omega
    omega
  | challenge _ ih | decap _ ih =>
    first | refine .challenge ?_ (fun z => ih z le_rfl) | refine .decap ?_ (fun z => ih z le_rfl)
    rw [Nat.succ_mul] at h
    have hb : interface p u ≤ cycle p u := by unfold cycle; omega
    omega

namespace Family
variable {users width : ℕ → ℕ} (a : Family p users width)
    (n : ℕ) [NeZero (users n)] (T : Table p) (pk : Fin (users n) → Pub p)

def operations := a.uniform.time n * cycle p (users n) + 1

theorem priced : Priced T (a.operations n) ((a.strategy n T).play pk) :=
  (a.scheduled n T pk).price
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (a.uniform.length n pk)) 1)

include a in
theorem width_poly : Poly width :=
  a.widthGen.polynomial.of_le fun n => by simpa using (a.widthGen.length n ())

/-- Includes generation of both unary counters and an initialization scan.
We reserve a full scan of all live wires per emitted symbol for cursor and
instruction management in addition to the costs of the scheduled actions. -/
def time :=
  a.uniform.time n + a.widthGen.time n + a.boundGen.time n +
    (a.uniform.time n + 1) * (wires p (width n) (users n) + 1) + a.operations n

def space :=
  a.uniform.space n (users n * (8*p.pkBytes)) +
    a.widthGen.space n 0 + a.boundGen.space n 0 + wires p (width n) (users n)

theorem generator_space {k : ℕ} (hk : k ≤ a.uniform.time n) :
    (a.uniform.machine.run n (sourceInput pk) k).space ≤ a.space n :=
  (a.uniform.space_bound n pk (sourceInput_exact pk).le hk).trans (by unfold space;omega)

theorem preservation (hu : Poly users) : Poly a.time ∧ Poly a.space := by
  have one := Poly.const 1
  have hport := Poly.const (frameWidth p)
  have hr := Poly.const (replyWidth p)
  have hw := a.width_poly.add one
  have hbank := ((hport.add hw).add (hport.add one)).add
    ((((((Poly.const 3).mul hw).add hu).add hr).add (Poly.const (latchWidth p))).add one)
  have ht := a.uniform.polynomial
  have rate := ((Poly.const (localRate (frameWidth p))).add
    (((hu.add ((Poly.const 2).mul hr)).add (Poly.const (latchWidth p))).add one)).add one
  exact ⟨((((ht.add a.widthGen.polynomial).add a.boundGen.polynomial).add
      ((ht.add one).mul (hbank.add one))).add ((ht.mul rate).add one)),
    (((a.uniform.space_poly (hu.mul (Poly.const (8*p.pkBytes)))).add
      (a.widthGen.space_poly (Poly.const 0))).add
      (a.boundGen.space_poly (Poly.const 0))).add hbank⟩

end Family
end
end Frodo.Security.SeedOnly.UniformGate.Source
