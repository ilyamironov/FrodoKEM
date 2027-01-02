import BitRecordMove
import BitMux
import RouteReadBits

/-! Private port preparation from routed, low-bit-first input fields.
The address layout is fixed by the profile and the step. Its controls
are wires in the digest, selected message, body, salt, fallback and
temporary key registers, or the specified padding constants. The only
data-dependent choice is made by the three gates per destination bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion PrivateCoins
open Figure5LimitedEncoding (basis bits bit pad)
open QuantumLimitedBitCost (reversibleGates)
open QuantumPuncture Structural.Control Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {q : ℕ}

theorem octets (z : Buf p) :
    List.ofFn z = Figure5Wire.field ((bitsOf p).symm z) := by
  have self : privateCode p ((bitsOf p).symm z) = z := (bitsOf p).apply_symm_apply z
  apply List.ext_getElem
  · simp [width,Nat.mul_comm]
  intro i hi hj
  have hw : i < width p := by simpa using hi
  have e := StructPort.Measured.private_bits ((bitsOf p).symm z) ⟨i,hw⟩
  rw [self] at e
  rw [List.getElem_ofFn]
  simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using e

abbrev Bus (p : Profile) := Bool × Bits (bits p) × Bits (bits p)
def padded (p : Profile) (xs : List Bool) : Bits (bits p) := fun j => pad xs j

/-- Both sides are views of the existing wires. The absent selection
has no message, so the message wires are zero in that case. -/
def keyBus (x : Input p) : Bus p :=
  let d := Figure5Wire.field x.1
  let s := Figure5Wire.field x.2.2.2.1
  let m := x.2.2.2.2.elim (vacant p) (fun a => privateCode p a.2.1)
  (x.2.2.2.2.isSome,padded p (d ++ List.ofFn (vacant p) ++ s),
    padded p (d ++ List.ofFn m ++ s))

def finishBus (x : Input p) (k : Buf p) : Bus p :=
  let prefixBits := (Figure5Profile.wire p).ct x.2.2.1 ++ Figure5Wire.field x.2.2.2.1
  (x.2.2.2.2.isSome,padded p (prefixBits ++ Figure5Wire.field x.2.1),
    padded p (prefixBits ++ List.ofFn k))

def prepare (bus : Bus p) :=
  BitMux.run BitMux.forward bus.1 bus.2.1 bus.2.2 (fun _ => false)

theorem key_route (x : Input p) : prepare (keyBus x) = privateAddr p (keyInput x) := by
  rw [prepare,(BitMux.route _ _ _).1]
  rcases x with ⟨d,fb,body,s,_|a⟩
  · simp only [keyBus,Option.isSome_none,Bool.false_eq_true,ite_false,octets]
    rfl
  · have e : (bitsOf p).symm (privateCode p a.2.1) = a.2.1 :=
      (bitsOf p).symm_apply_apply _
    simp only [keyBus,Option.isSome_some,ite_true,Option.elim_some,octets,e]
    rfl

theorem finish_route (x : Input p) (k : Buf p) :
    prepare (finishBus x k) = privateAddr p (finishInput x k) := by
  rw [prepare,(BitMux.route _ _ _).1]
  rcases x with ⟨d,fb,body,s,_|a⟩
  · rfl
  · simp only [finishBus,Option.isSome_some,ite_true,octets]
    rfl

def issue (c : Coins p q) (bus : Bus p) (out : Buf p) :=
  let y := prepare bus
  let result := Horner.measured p (fun i => bit (y i))
      (fun j => (basis p).equivFun (c j)) out 0
  let clear := BitMux.run BitMux.back bus.1 bus.2.1 bus.2.2 y
  (result.1,clear,result.2+BitMux.price (bits p))

theorem issue_ok (c : Coins p q) (bus : Bus p) (out : Buf p)
    (a : Figure5QuantumCPA.Addr p) (matchesAddr : prepare bus = privateAddr p a) :
    (issue c bus out).1 = (QROM.wordXor out (privateCode p (PrivateCoins.eval c a)),0) ∧
    (issue c bus out).2.1 = (fun _ => false) ∧
    (issue c bus out).2.2 ≤ queryWork q (bits p) + 6*bits p := by
  have clear := (BitMux.route bus.1 bus.2.1 bus.2.2).2
  refine ⟨?_,clear.1,?_⟩
  · unfold issue
    rw [matchesAddr]
    exact (primitive c a out).1
  · unfold issue
    rw [matchesAddr,clear.2]
    exact Nat.add_le_add_right (primitive c a out).2.1 _

def dispatch (c : Coins p q) (b : Field p) : Step → Reg p → Reg p
  | .key, (x,k,t,r) => (x,(issue c (keyBus x) k).1.1,t,r)
  | .finish, (x,k,t,r) => (x,k,(issue c (finishBus x k) t).1.1,r)
  | .offset, z => step (PrivateCoins.eval c) b .offset z
  | .transfer, z => step (PrivateCoins.eval c) b .transfer z

theorem dispatch_eq (c : Coins p q) (b : Field p) :
    dispatch c b = step (PrivateCoins.eval c) b := by
  funext s z
  rcases z with ⟨x,k,t,r⟩
  cases s with
  | key => rw [dispatch,step,(issue_ok c _ k _ (key_route x)).1]
  | finish => rw [dispatch,step,(issue_ok c _ t _ (finish_route x k)).1]
  | offset | transfer => rfl

theorem implementation (c : Coins p q) (b : Field p) (z : Reg p) :
    program.foldl (fun a s => dispatch c b s a) z = perm (PrivateCoins.eval c) b z := by
  rw [dispatch_eq]
  rfl

/-- The inputs to this bound are the two already routed user banks,
the binary ciphertext, salt and selection. The cost includes computing
and erasing the two private addresses on both traversals. -/
theorem address_cost (p : Profile) (users q : ℕ) :
    let w := width p
    let m := bits p
    let hash := 2 * reversibleGates (basis p) (2*q) + w
    let move := cost (portWidth p) (code (Header p) (input w) (0 : Fin 1))
    4*users*w + (program.map (tariff w hash (BitMux.price m) move)).sum ≤
      work users w m q (6*m) ∧
    users + users*(w+w) + seedBits q m + 6*w + m + 0 + aux w + Horner.scratch p (2*q) ≤
      space users w m q 0 := by
  have eq : BitMux.price (bits p) = 6*bits p :=
    (BitMux.route false (fun _ => false : Bits (bits p)) (fun _ => false)).2.2
  dsimp only
  rw [eq]
  exact measured p users q (6*bits p) 0

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply
