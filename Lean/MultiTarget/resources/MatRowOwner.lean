import MatRowCost
import QSelected

/-! The owner selected by a digest controls both the public-key and
matrix copies. The owner search is undone after clearing both copies,
even when multiple keys have the same digest. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
namespace Cached
open Arithmetic
variable {u : ℕ}

/-- Each selected coefficient uses d Toffolis per user. -/
def fetch (A : Fin u → Matrix p) (sel : Bits u) (dst : Matrix p) : Matrix p :=
  fun j k => (QSelected.fetchWord (fun i => BitVec.ofFin (A i j k)) sel (BitVec.ofFin (dst j k))).toFin

def blankMatrix (p : Profile) : Matrix p := fun _ _ => 0

theorem fetch_blank (A : Fin u → Matrix p) (i : Fin u) :
    fetch A (Owner.hot i) (blankMatrix p) = A i := by
  funext j k
  rw [fetch,QSelected.fetchWord_eq]
  exact (congrArg BitVec.toFin (BitVec.zero_xor (x := BitVec.ofFin (A i j k)))).trans
    (BitVec.toFin_ofFin _)

theorem fetch_inv (A : Fin u → Matrix p) (i : Fin u) (dst : Matrix p) :
    fetch A (Owner.hot i) (fetch A (Owner.hot i) dst) = dst := by
  funext j k
  simp only [fetch,BitVec.ofFin_toFin,QSelected.fetchWord_inv,BitVec.toFin_ofFin]

def copyWidth (p : Profile) := QSelected.keyWidth p + p.n*p.n*p.d

def routedGates (p : Profile) (u : ℕ) :=
  2*Owner.gates p u + 2*u*copyWidth p + compareBound p

def routedSpace (p : Profile) (u : ℕ) :=
  Owner.scratch p u + u + copyWidth p + compareAux p

structure Result (p : Profile) (u : ℕ) where
  bit : Bool
  key : Pub p
  matrix : Matrix p
  owner : Bits u
  work : ℕ

variable [NeZero u] (keys : Fin u → Pub p) (A : Fin u → Matrix p) (dg : Fin u → Field p)
    (m : Field p) (raw : Row p .enc) (ct : Body p) (b : Bool)

/-- The tagged row has already been obtained. The comparison reuses it
and the cached public matrix without any additional oracle requests. -/
def route (sel : Bits u) : Result p u :=
  let who := Owner.route p dg sel (PortGate.blank _)
  let pk := QSelected.fetch keys who.answer (QSelected.emptyKey p)
  let a := fetch A who.answer (blankMatrix p)
  let start := initial a pk (zeroBody p)
  let test := compareRun m raw ct b start
  let key := QSelected.fetch keys who.answer pk
  let matrix := fetch A who.answer a
  let clear := Owner.route p dg sel who.answer
  ⟨test.2,key,matrix,clear.answer,who.work + clear.work + 2*u*copyWidth p +
    compareWork m raw ct b start⟩

theorem route_eq (i : Fin u) :
    let j := Wire.digestOwner p dg (dg i)
    route keys A dg m raw ct b (Owner.hot i) =
      ⟨b ^^ decide (ct = fromRow (A j) (keys j) m raw), QSelected.emptyKey p,blankMatrix p,
       PortGate.blank _,2*Owner.gates p u + 2*u*copyWidth p +
          compareWork m raw ct b (initial (A j) (keys j) (zeroBody p))⟩ := by
  intro j
  have idx : (Owner.route p dg (Owner.hot i) (PortGate.blank _)).answer = Owner.hot j := by
    rw [Owner.route_eq]
    funext k
    simp [j,QROM.wordXor,PortGate.blank]
  have erase : (Owner.route p dg (Owner.hot i)
      (Owner.route p dg (Owner.hot i) (PortGate.blank _)).answer).answer =
      PortGate.blank _ := Owner.search_inv ..
  have price (x : Bits u) : (Owner.route p dg (Owner.hot i) x).work = Owner.gates p u := by
    rw [Owner.route_eq]
  unfold route
  dsimp only
  rw [erase,price,price,idx,QSelected.fetch_inv,fetch_inv,QSelected.fetch_zero,fetch_blank,
    compare_clean,← two_mul]

theorem routed_check (base : Ietf.Primitives) (T : Table p) (s : Seed p) (i : Fin u) :
    let j := Wire.digestOwner p dg (dg i)
    let z := route keys (registered (ofBase p base) keys) dg m (T .enc s) ct b (Owner.hot i)
    z.bit = (b ^^ decide (ct = (pke p (primitives p base T)).encrypt (keys j) m s)) ∧
      z.key = QSelected.emptyKey p ∧ z.matrix = blankMatrix p ∧ z.owner = PortGate.blank _ ∧
      z.work ≤ routedGates p u := by
  intro j z
  unfold z
  rw [route_eq,← encrypt_ofBase]
  exact ⟨rfl,rfl,rfl,rfl,Nat.add_le_add_left (compare_cost ..) _⟩

theorem linear (p : Profile) (u : ℕ) :
    routedGates p u = (2*(18*(8*p.secBytes)+10)+2*copyWidth p)*u + 8 + compareBound p ∧
    routedSpace p u = 3*u + 16*p.secBytes + 2 + copyWidth p + compareAux p := by
  rw [routedGates,routedSpace,(Owner.linear p u).1,(Owner.linear p u).2]
  constructor <;> ring

end Cached
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
