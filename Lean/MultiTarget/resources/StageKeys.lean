import RouteGenerated
import DirectEventCertified
import StructExprPrice

/-! Compact selectors for the adaptive input layer.

Public comparisons are resolved by the gate reader. A saved digest needs
one equality test. A candidate response needs a second one at a fixed
address, because the first equality pins the digest in that address.
These tests use the wires populated by the actual loader. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

variable {I : Type}

/-- Split a byte string into two equally long, disjoint groups of bits. -/
def pairIndex (n : ℕ) : Fin (n*4) ⊕ Fin (n*4) ≃ Fin (n*8) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- A three-input LUT compares two bits at once and conjoins the
accumulated result. There is one LUT per pair of input bits. -/
def pairExpr (n : ℕ) (sel : Fin (n*8) → I) (v : Bits (n*8)) :
    List (Fin (n*4)) → Expr I
  | [] => .bit true
  | j :: js =>
    let l := pairIndex n (.inl j)
    let r := pairIndex n (.inr j)
    .lut (fun a b c => (decide (a = v l) && decide (b = v r)) && c)
      (.var (sel l)) (.var (sel r)) (pairExpr n sel v js)

theorem pairExpr_size (n : ℕ) (sel : Fin (n*8) → I) (v : Bits (n*8))
    (js : List (Fin (n*4))) : (pairExpr n sel v js).size = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [pairExpr,Expr.size,ih,Nat.zero_add,List.length_cons]

theorem pairExpr_eval (n : ℕ) (sel : Fin (n*8) → I) (v : Bits (n*8)) (x : I → Bool) :
    (pairExpr n sel v (Rank.ordered (Fin (n*4)))).eval x = true ↔ x ∘ sel = v := by
  let ok := fun j => x (sel j) = v j
  have test (js : List (Fin (n*4))) : (pairExpr n sel v js).eval x = true ↔
      ∀ j ∈ js, ok (pairIndex n (.inl j)) ∧ ok (pairIndex n (.inr j)) := by
    induction js with
    | nil => simp [pairExpr,Expr.eval]
    | cons j js ih =>
      simp only [pairExpr,Expr.eval,Bool.and_eq_true,ih,List.forall_mem_cons]
      exact and_congr (and_congr decide_eq_true_iff decide_eq_true_iff) Iff.rfl
  rw [test]
  constructor
  · intro h
    funext i
    obtain ⟨j,rfl⟩ := (pairIndex n).surjective i
    cases j with
    | inl j => exact (h j (Rank.mem_ordered _)).1
    | inr j => exact (h j (Rank.mem_ordered _)).2
  · intro h j _
    exact ⟨congrFun h _,congrFun h _⟩

/-- Only the digest and the selected pre-key can still depend on the saved
bank. Fold all other comparisons into a Boolean before choosing a formula. -/
inductive MatchKey (p : Profile)
  | known (b : Bool)
  | digest (pk : Pub p) (d : Field p)
  deriving Fintype

inductive LoadKey (p : Profile)
  | check (k : MatchKey p)
  | derive (pk : Pub p) (d m : Field p) (s : Salt p) (y : Field p)
  deriving Fintype

theorem matchKey_card (p : Profile) :
    Fintype.card (MatchKey p) = 2 + Fintype.card (Pub p) * Fintype.card (Field p) := by
  simp only [← Fintype.card_congr (MatchKey.proxyTypeEquiv p),
    Fintype.card_sum,Fintype.card_sigma,Fintype.card_bool,Finset.sum_const,
    Finset.card_univ,smul_eq_mul]

theorem loadKey_card (p : Profile) :
    Fintype.card (LoadKey p) = Fintype.card (MatchKey p) +
      Fintype.card (Pub p) * (Fintype.card (Field p) * (Fintype.card (Field p) *
        (Fintype.card (Salt p) * Fintype.card (Field p)))) := by
  simp only [← Fintype.card_congr (LoadKey.proxyTypeEquiv p),
    Fintype.card_sum,Fintype.card_sigma,Finset.sum_const,Finset.card_univ,smul_eq_mul]

def matchValue (h : Tape p) : MatchKey p → Bool
  | .known b => b
  | .digest pk d => decide ((splitTape p h).1 pk = d)

def loadValue (h : Tape p) : LoadKey p → Bool
  | .check k => matchValue h k
  | .derive pk d m s y =>
    let rs := splitTape p h
    decide ((rs.1 pk,rs.2.1 (rs.1 pk,m,s)) = (d,y))

def rowExpr (sel : Fin (MatrixOracle.slots p) → I) (a : Figure5QuantumCPA.Addr p)
    (y : Field p) : Expr I :=
  pairExpr p.secBytes (fun j => sel ((MatrixOracle.index p).symm (.inr (a,j))))
    (privateCode p y) (Rank.ordered (Fin (p.secBytes*4)))

def matchExpr (sel : Fin (MatrixOracle.slots p) → I) : MatchKey p → Expr I
  | .known b => .bit b
  | .digest pk d => rowExpr sel (.inl pk) d

def loadExpr (sel : Fin (MatrixOracle.slots p) → I) : LoadKey p → Expr I
  | .check k => matchExpr sel k
  | .derive pk d m s y => Source.Adaptive.Readout.both
      (rowExpr sel (.inl pk) d) (rowExpr sel (.inr (.inl (d,m,s))) y)

theorem rowExpr_size (sel : Fin (MatrixOracle.slots p) → I)
    (a : Figure5QuantumCPA.Addr p) (y : Field p) :
    (rowExpr sel a y).size = p.secBytes*4 := by
  rw [rowExpr,pairExpr_size,Rank.length_ordered,Fintype.card_fin]

theorem matchExpr_size (sel : Fin (MatrixOracle.slots p) → I) (k : MatchKey p) :
    (matchExpr sel k).size ≤ p.secBytes*4 := by
  cases k with
  | known b => exact Nat.zero_le _
  | digest pk d => exact (rowExpr_size sel (.inl pk) d).le

theorem loadExpr_size (sel : Fin (MatrixOracle.slots p) → I) (k : LoadKey p) :
    (loadExpr sel k).size ≤ 2*(p.secBytes*4)+1 := by
  cases k with
  | check k =>
    rw [loadExpr]
    have := matchExpr_size sel k
    omega
  | derive pk d m s y =>
    simp only [loadExpr,Source.Adaptive.Readout.both,Expr.size,rowExpr_size]
    omega

variable (sel : Fin (MatrixOracle.slots p) → I) (x : I → Bool) (h : Tape p) (T : Table p)

theorem rowExpr_eval (a : Figure5QuantumCPA.Addr p) (y : Field p)
    (hx : x ∘ sel = Fetch.saved (MatrixOracle.index p) h T) :
    (rowExpr sel a y).eval x = true ↔ h a = y := by
  have get : x ∘ (fun j => sel ((MatrixOracle.index p).symm (.inr (a,j)))) =
      privateCode p (h a) := by
    funext j
    have t := congrFun hx ((MatrixOracle.index p).symm (.inr (a,j)))
    simpa only [Fetch.saved,Function.comp_apply,Equiv.apply_symm_apply,Fetch.bit] using t
  simp only [rowExpr,pairExpr_eval,get,
    (privateCode p).injective.eq_iff]

theorem matchExpr_eval (k : MatchKey p)
    (hx : x ∘ sel = Fetch.saved (MatrixOracle.index p) h T) :
    (matchExpr sel k).eval x = matchValue h k := by
  cases k with
  | known b => rfl
  | digest pk d =>
    apply Bool.eq_iff_iff.mpr
    rw [matchExpr,rowExpr_eval sel x h T _ _ hx,matchValue,decide_eq_true_eq]
    rfl

theorem loadExpr_eval (k : LoadKey p)
    (hx : x ∘ sel = Fetch.saved (MatrixOracle.index p) h T) :
    (loadExpr sel k).eval x = loadValue h k := by
  cases k with
  | check k => exact matchExpr_eval sel x h T k hx
  | derive pk d m s y =>
    apply Bool.eq_iff_iff.mpr
    simp only [loadExpr,Source.Adaptive.Readout.both,Expr.eval,Bool.and_eq_true,
      rowExpr_eval sel x h T _ _ hx,loadValue,decide_eq_true_eq,Prod.mk.injEq]
    change h (.inl pk) = d ∧ h (.inr (.inl (d,m,s))) = y ↔
      h (.inl pk) = d ∧ h (.inr (.inl (h (.inl pk),m,s))) = y
    exact and_congr_right (fun e => by rw [e])

abbrev SlotData (p : Profile) := Salt p × Field p × Field p × Body p × Field p

def slotData (z : Packet p u c) (j : Source.Adaptive.Readout.Slot u c) : SlotData p :=
  (z.1.salt j,z.1.pads.1 j,z.1.pads.2 j,z.1.body j,z.1.candidate j)

def knownKey (a t : Source.Adaptive.Readout.Data p) : LoadKey p := .check (.known (decide (a = t)))

def challengeData (r : SlotData p) : Source.Adaptive.Readout.Data p :=
  some (.inl ((r.2.2.2.1,r.1),r.2.2.1))

def requestArg (q : Source.Cipher p × Option (Derive p)) := q.2.map (fun x => (x.2.1,q.1.2))

def requestData : Source.Adaptive.Readout.Data p → Option (Field p × Field p)
  | some (.inr z) => some z
  | _ => none

def requestKey (pk : Pub p) (fb : Field p) (a : Option (Field p × Salt p))
    (v : Option (Field p × Field p)) : LoadKey p :=
  match v with
  | none => .check (.known false)
  | some (d,y) =>
    match a with
    | none => .check (if fb = y then .digest pk d else .known false)
    | some (m,s) => .derive pk d m s y

def matchTest (r : SlotData p) : (Derive p ⊕ Final p) → Bool ⊕ Field p
  | .inl a =>
    if a.2 = (r.2.2.2.2,r.1) then .inr a.1 else .inl false
  | .inr a => .inl (decide (a = (r.2.2.2.1,r.1,TwoMarks.pad r.2.1 r.2.2.2.2)))

def matchKey (pk : Pub p) : Bool ⊕ Field p → MatchKey p
  | .inl b => .known b
  | .inr d => .digest pk d

variable [NeZero u] (z : Packet p u c)

/-- In particular the matrix is chosen by the actual digest owner, even
when several users have the same digest. -/
def context (h : Tape p) (T : Table p) : Source.Adaptive.Readout.View p u c :=
  let rs := splitTape p h
  let g := rs.1
  let v := z.1
  let aux : Shared.Coins p u c := (rs.2.1,rs.2.2,v.pads)
  let enc := MatrixOracle.reencrypt z.2 v.keys g T
  Transport.context (g ∘ v.keys) v.fallback enc TwoMarks.pad v.salt aux v.body

def loadAt (a : Address p u c × Source.Adaptive.Readout.Data p) : LoadKey p :=
  match a.1 with
  | none => knownKey none a.2
  | some (.inl j) => knownKey (challengeData (slotData z j)) a.2
  | some (.inr (i,q)) => requestKey (z.1.keys i) (z.1.fallback i) (requestArg q) (requestData a.2)

def matchAt (a : Source.Adaptive.Readout.Slot u c × (Derive p ⊕ Final p)) : MatchKey p :=
  matchKey (z.1.keys a.1.1) (matchTest (slotData z a.1) a.2)

theorem loadAt_eval (a : Address p u c × Source.Adaptive.Readout.Data p)
    (h : Tape p) (T : Table p) (b : Field p) :
    loadValue h (loadAt z a) =
      env (context z h T) z.1.candidate b b (Classical.arbitrary _) (fun _ => false)
        (w:=w) (.inl a) := by
  rcases a with ⟨_|j|⟨i,q⟩,t⟩
  · rfl
  · rfl
  apply Bool.eq_iff_iff.mpr
  rw [loadAt]
  rcases t with _|y|⟨d,y⟩
  · simp [requestData,requestKey,loadValue,matchValue,
      Source.Adaptive.Readout.env,load]
  · simp [requestData,requestKey,loadValue,matchValue,
      Source.Adaptive.Readout.env,load]
  rcases q with ⟨ct,_|a⟩
  · simp only [requestArg,requestData,requestKey,Option.map_none,loadValue,
      Source.Adaptive.Readout.env,load,Option.getD_none,
      decide_eq_true_eq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq]
    split
    · rename_i he
      simp only [matchValue,decide_eq_true_eq]
      exact ⟨fun e => ⟨e,he⟩,fun e => e.1⟩
    · rename_i he
      exact ⟨fun e => (Bool.false_ne_true e).elim,fun e => (he e.2).elim⟩
  · simp only [requestArg,requestData,requestKey,Option.map_some,loadValue,
      Source.Adaptive.Readout.env,load,Option.getD_some,decide_eq_true_eq,
      Option.some.injEq,Sum.inr.injEq]
    rfl

theorem matchAt_eval (a : Source.Adaptive.Readout.Slot u c × (Derive p ⊕ Final p))
    (h : Tape p) (T : Table p) (b : Field p) :
    matchValue h (matchAt z a) =
      env (context z h T) z.1.candidate b b (Classical.arbitrary _) (fun _ => false)
        (w:=w) (.inr (.inl a)) := by
  rcases a with ⟨j,⟨d,v⟩|a⟩
  · apply Bool.eq_iff_iff.mpr
    rw [matchAt,matchTest]
    split
    · rename_i he
      simp only [matchKey,matchValue,env,decide_eq_true_eq,Prod.mk.injEq]
      exact ⟨fun e => ⟨e.symm,he⟩,fun e => e.1.symm⟩
    · rename_i he
      simp only [matchKey,matchValue,env,decide_eq_true_eq,Prod.mk.injEq]
      exact ⟨fun e => (Bool.false_ne_true e).elim,fun e => (he e.2).elim⟩
  · rfl

section Primitives

private theorem pairLut (l r : Bool) :
    (QuantumSparseStorage.Reversible.compile (fun a b c => (decide (a = l) && decide (b = r)) && c)).length ≤ 7 := by
  cases l <;> cases r <;> decide

private theorem pairBuild (B : StructExpr.Bank I n) (H : Type) (m : ℕ)
    (sel : Fin (m*8) → I) (v : Bits (m*8)) (js : List (Fin (m*4))) (j : ℕ) :
    (StructExpr.build B H (pairExpr m sel v js) j).length ≤ 9*js.length+1 := by
  induction js generalizing j with
  | nil => simp [pairExpr,StructExpr.build]
  | cons i js ih =>
    have tail := ih (j+1+1)
    have lutSize := pairLut (v (pairIndex m (.inl i))) (v (pairIndex m (.inr i)))
    simp only [pairExpr,StructExpr.build,StructExpr.lut,StructExpr.root,Expr.size,Nat.mul_zero,Nat.add_zero,
      List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

variable (B : StructExpr.Bank I n) (H : Type)

private theorem rowBuild (a : Figure5QuantumCPA.Addr p) (y : Field p) (j : ℕ) :
    (StructExpr.build B H (rowExpr sel a y) j).length ≤ 9*(p.secBytes*4)+1 := by
  unfold rowExpr
  exact (pairBuild B H _ _ _ _ j).trans (by rw [Rank.length_ordered,Fintype.card_fin])

private theorem matchBuild (k : MatchKey p) (j : ℕ) :
    (StructExpr.build B H (matchExpr sel k) j).length ≤ 9*(p.secBytes*4)+1 := by
  cases k with
  | known b => cases b <;> simp [matchExpr,StructExpr.build]
  | digest pk d => exact rowBuild sel B H (.inl pk) d j

private theorem loadBuild (k : LoadKey p) (j : ℕ) :
    (StructExpr.build B H (loadExpr sel k) j).length ≤ 18*(p.secBytes*4)+10 := by
  cases k with
  | check key =>
    rw [loadExpr]
    have := matchBuild sel B H key j
    omega
  | derive pk d m s y =>
    have a := rowBuild sel B H (.inl pk) d j
    have b := rowBuild sel B H (.inr (.inl (d,m,s))) y (StructExpr.root (rowExpr sel (.inl pk) d) j + 1)
    have c : (QuantumSparseStorage.Reversible.compile (fun u v _ => u && v)).length = 8 := by decide
    simp only [loadExpr,Source.Adaptive.Readout.both,StructExpr.build,StructExpr.lut,List.length_append,
      List.length_map,Bool.false_eq_true,ite_false,List.length_nil,c]
    omega

private theorem emitCharge (e : Expr I) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (3*e.size+2) → Fin n) (rate K : ℕ)
    (h : (StructExpr.build (StructExpr.location e src dst tmp) H e 0).length ≤ K) :
    Structural.Control.cost rate (StructExpr.emit H e src dst tmp) ≤ 2*K+1 := by
  rw [StructPort.Route.price_eq (StructExpr.plain H e src dst tmp)]
  simp only [StructExpr.emit,StructExpr.finish,Structural.Control.undo,List.length_append,List.length_map,
    List.length_reverse,List.length_cons,List.length_nil]
  omega

/-- X, CNOT and Toffoli count including the copy and uncomputation. -/
theorem matchExpr_primitives (k : MatchKey p) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (3*(matchExpr sel k).size+2) → Fin n) (rate : ℕ) :
    Structural.Control.cost rate (StructExpr.emit H (matchExpr sel k) src dst tmp) ≤ 9*(p.secBytes*8)+3 :=
  (emitCharge H _ src dst tmp rate _ (matchBuild sel _ H k 0)).trans (by omega)

/-- A derived reply charges both rows, the conjunction, the copy to the
destination and the inverse circuit. This also covers every shorter case. -/
theorem loadExpr_primitives (k : LoadKey p) (src : I → Fin n) (dst : Fin n)
    (tmp : Fin (3*(loadExpr sel k).size+2) → Fin n) (rate : ℕ) :
    Structural.Control.cost rate (StructExpr.emit H (loadExpr sel k) src dst tmp) ≤ 18*(p.secBytes*8)+21 :=
  (emitCharge H _ src dst tmp rate _ (loadBuild sel _ H k 0)).trans (by omega)

end Primitives

end
end Frodo.Security.SeedOnly.UniformGate.Stage
