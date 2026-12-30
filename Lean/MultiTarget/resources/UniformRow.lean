import UniformRowTable

/-! A reversible body comparison for one public key, message and supplied
encryption seed. The fixed-profile literal bank enumerates the complete
graph of encryption on these inputs and one possible expansion response.
Neither the bank nor its encoding depends on the shared oracle T. This is
a finite, potentially exponential, implementation for a single row. -/
namespace Frodo.Security.SeedOnly.UniformGate.RowCheck
open Frodo Figure5Profile Figure5Expansion Figure5Matching QuantumPuncture
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 7500
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 400
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}

abbrev Data (p : Profile) := Pub p × Field p × Body p
abbrev Head (p : Profile) := Shared.Address p × Bits (rowBits p) × Data p
abbrev Reg (p : Profile) := Core (Head p) 1
abbrev Input (p : Profile) := Seed p × Pub p × Field p × Row p .enc

def headWidth (p : Profile) :=
  keyBits p + (rowBits p + (8*p.pkBytes + (8*p.secBytes +
    8*(p.packedBytes 8 p.n + p.packedBytes 8 8))))

def encoding (p : Profile) : Head p ↪ Bits (headWidth p) :=
  let key : Pub p ↪ Bits (8*p.pkBytes) :=
    ⟨fun x => bytes _ (Ietf.publicBytes (AlgebraicIetf.publicTo p x)),
      fun _ _ h => Figure5Wire.pk_field_inj p (congrArg Figure5Wire.field ((bytes _).injective h))⟩
  let body : Body p ↪ Bits (8*(p.packedBytes 8 p.n+p.packedBytes 8 8)) :=
    ⟨fun x => let y := AlgebraicIetf.bodyTo p x
              bytes _ (y.c1.append y.c2),
      fun _ _ h => Figure5Wire.body_field_inj p (congrArg Figure5Wire.field ((bytes _).injective h))⟩
  pair (publicAddr p) (pair (Function.Embedding.refl _) (pair key (pair (bytes _) body)))

/-- The seed is already on the encryption-address wires. The response
bank and the one-bit output are separate registers. -/
def blank (pk : Pub p) (m : Field p) (r : Seed p) (ct : Body p) (b : Bool) : Reg p :=
  ((.inr r,PortGate.blank _,pk,m,ct),wire b)

def filled (T : Table p) (pk : Pub p) (m : Field p) (r : Seed p) (ct : Body p) : Head p :=
  (.inr r,publicCode p (Shared.read T (.inr r)),pk,m,ct)

def literal (base : Ietf.Primitives) (x : Input p) : Head p :=
  let ans : Shared.Answer p := .inr x.2.2.2
  let ct := encryptBuffer p base x.2.1 x.2.2.1 x.1 (Shared.Program.buffer ans)
  (.inr x.1,publicCode p ans,x.2.1,x.2.2.1,ct)

def rows (p : Profile) (base : Ietf.Primitives) : List (Head p) :=
  (Finset.univ.image (literal (p:=p) base)).toList

theorem rows_distinct (p : Profile) (base : Ietf.Primitives) : (rows p base).Nodup :=
  Finset.nodup_toList _

theorem rows_bound (p : Profile) (base : Ietf.Primitives) :
    (rows p base).length ≤ Fintype.card (Input p) := by
  rw [rows,Finset.length_toList]
  exact Finset.card_image_le.trans (le_of_eq (Finset.card_univ))

theorem rows_match (base : Ietf.Primitives) (T : Table p)
    (pk : Pub p) (m : Field p) (r : Seed p) (ct : Body p) :
    filled T pk m r ct ∈ rows p base ↔ ct = (pke p (primitives p base T)).encrypt pk m r := by
  rw [←Shared.Program.encryption_eq]
  change _ ↔ ct = encryptBuffer p base pk m r (Shared.Program.buffer (.inr (T .enc r)))
  rw [rows,Finset.mem_toList,Finset.mem_image]
  constructor
  · rintro ⟨⟨s,k,v,y⟩,_,eq⟩
    simp only [literal,filled,Shared.read,Prod.mk.injEq,Sum.inr.injEq] at eq
    obtain ⟨rfl,hy,rfl,rfl,rfl⟩ := eq
    rw [Sum.inr.inj ((publicCode p).injective hy)]
  · rintro rfl
    exact ⟨(r,pk,m,T .enc r),Finset.mem_univ _,rfl⟩

def view (p : Profile) :
    Reg p ≃ QROM.Basis (Shared.Address p) (Data p × Bits 1) (rowBits p) where
  toFun x := (x.1.1,x.1.2.1,x.1.2.2,x.2)
  invFun x := ((x.1,x.2.1,x.2.2.1),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def lookup (p : Profile) : Shared.Circuit p (Reg p) :=
  .lookup (H:=Data p × Bits 1) (b:=rowBits p) (view p) (publicCode p)

def circuit (p : Profile) (base : Ietf.Primitives) : Shared.Circuit p (Reg p) :=
  .seq (.seq (lookup p) (matrix p (rows p base))) (lookup p)

theorem exact_calls (p : Profile) (base : Ietf.Primitives) :
    (circuit p base).queries = 2 := by
  simp only [Shared.Circuit.queries,circuit,Shared.Circuit.charge,matrix_charge,lookup]
  simp

theorem lookup_action (T : Table p) (ψ : State (Reg p)) (a : Shared.Address p)
    (y : Bits (rowBits p)) (z : Data p) (q : Bits 1) :
    (lookup p).run T ψ ((a,y,z),q) =
      ψ ((a,QROM.wordXor y (publicCode p (Shared.read T a)),z),q) :=
  Shared.query_apply (view p) (publicCode p) T ψ a y (z,q)

theorem lookup_blank (T : Table p) (ψ : State (Reg p))
    (pk : Pub p) (m : Field p) (r : Seed p) (ct : Body p) (b : Bool) :
    (lookup p).run T ψ (blank pk m r ct b) = ψ (filled T pk m r ct,wire b) := by
  rw [blank,lookup_action]
  have zero (x : Bits (rowBits p)) : QROM.wordXor (PortGate.blank _) x = x := by
    funext i
    simp [PortGate.blank,QROM.wordXor]
  rw [zero]
  rfl

theorem lookup_filled (T : Table p) (ψ : State (Reg p))
    (pk : Pub p) (m : Field p) (r : Seed p) (ct : Body p) (b : Bool) :
    (lookup p).run T ψ (filled T pk m r ct,wire b) = ψ (blank pk m r ct b) := by
  rw [filled,lookup_action]
  have zero (x : Bits (rowBits p)) : QROM.wordXor x x = PortGate.blank _ := by
    funext i
    simp [PortGate.blank,QROM.wordXor]
  rw [zero]
  rfl

theorem circuit_apply (base : Ietf.Primitives) (T : Table p) (ψ : State (Reg p))
    (pk : Pub p) (m : Field p) (r : Seed p) (ct : Body p) (b : Bool) :
    (circuit p base).run T ψ (blank pk m r ct b) =
      ψ (blank pk m r ct (b ^^ decide (ct = (pke p (primitives p base T)).encrypt pk m r))) := by
  rw [circuit, Shared.Circuit.run, Shared.Circuit.run,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, lookup_blank, matrix_apply T _ (rows_distinct ..), lookup_filled]
  apply congrArg (fun d => ψ (blank pk m r ct (b ^^ d)))
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  exact rows_match _ _ _ _ _ _

/-- On arbitrary superpositions no amplitude moves between distinct
(address, response, data) triples. In particular an initial state with
zero expansion register remains supported on that register value. -/
theorem no_garbage (base : Ietf.Primitives) (T : Table p) (ψ : State (Reg p))
    (a : Shared.Address p) (y : Bits (rowBits p)) (z : Data p) (b : Bool)
    (absent : ∀ c, ψ ((a,y,z),wire c) = 0) :
    (circuit p base).run T ψ ((a,y,z),wire b) = 0 := by
  rw [circuit,Shared.Circuit.run,Shared.Circuit.run,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,lookup_action,matrix_apply T _ (rows_distinct ..),
    lookup_action,QROM.wordXor_cancel,absent]

/-- Bound the output of the fixed precomputation even if every possible
combination of seed, key, message and expansion response is present.
Each comparison uses one constant enable wire and one scratch wire per
encoded input bit. Both are returned clean. -/
def gateBound (p : Profile) := fee (headWidth p) (Fintype.card (Input p))

def literalBits (p : Profile) := Fintype.card (Input p) * headWidth p
def liveBits (p : Profile) := (headWidth p + 1) + (headWidth p + 1)

theorem fee_bound (p : Profile) (base : Ietf.Primitives) :
    fee (headWidth p) (rows p base).length ≤ gateBound p :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (rows_bound p base)) _

theorem space_bound (p : Profile) (base : Ietf.Primitives) :
    ((rows p base).map (encoding p)).length * headWidth p ≤ literalBits p ∧
    Rewind.Storage.bits (Reg p) + (headWidth p+1) ≤ liveBits p := by
  rw [List.length_map]
  refine ⟨Nat.mul_le_mul_right _ (rows_bound p base),Nat.add_le_add_right ?_ _⟩
  exact (Rewind.Storage.encoding (Reg p) (headWidth p + 1)).mp
    ⟨pair (encoding p) (Function.Embedding.refl (Bits 1))⟩

/-- Both the logical circuit and its measured bit implementation target
the same answer bit. The expansion response is erased by a second call.
The tagged seed wires are the supplied input to this comparison. -/
theorem checked (base : Ietf.Primitives) (T : Table p) (ψ : State (Reg p))
    (pk : Pub p) (m : Field p) (r : Seed p) (ct : Body p) (b : Bool) :
    let dst := b ^^ decide (ct = (pke p (primitives p base T)).encrypt pk m r)
    let h := encoding p (filled T pk m r ct)
    let z := measure ((rows p base).map (encoding p)) (h,wire b) false (PortGate.blank _)
    (circuit p base).run T ψ (blank pk m r ct b) = ψ (blank pk m r ct dst) ∧
    (circuit p base).queries = 2 ∧ z.1 = (h,wire dst) ∧
    z.2.1 = false ∧ z.2.2.1 = PortGate.blank _ ∧ z.2.2.2 ≤ gateBound p := by
  intro dst h z
  refine ⟨circuit_apply _ _ _ _ _ _ _ _,exact_calls _ _,?_⟩
  unfold z h
  rw [measure_clean _ _ (rows_distinct ..)]
  refine ⟨?_,rfl,rfl,fee_bound p base⟩
  apply congrArg (fun d => (encoding p (filled T pk m r ct),wire (b ^^ d)))
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  exact rows_match _ _ _ _ _ _

/-- The literal bank is a single fixed circuit when the profile and
public primitives are fixed. The cost may be exponential in the profile
width. This theorem covers repetitions of this one body comparison only. -/
theorem poly (p : Profile) {N : ℕ → ℕ} (h : Simulation.Poly N) :
    Simulation.Poly (fun n => N n * (gateBound p + 2)) ∧
    Simulation.Poly (fun _ => liveBits p + literalBits p) :=
  ⟨h.mul (Simulation.Poly.const _), Simulation.Poly.const _⟩

end
end Frodo.Security.SeedOnly.UniformGate.RowCheck
