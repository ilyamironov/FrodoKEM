import SynthFieldWire
import RouteReadBits
import MatHeaderProgram

/-! Reversible preparation of a reply endpoint from operand wires.
The same sequence accepts every restore operand and every private hash
answer. The dirty reply and all source data may be entangled with the
operand. The nonblank flag and all auxiliary bits are computed and erased
within the block. -/
namespace Frodo.Security.SeedOnly.UniformGate.SynthField.Operand
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly Structural.Control
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates QuantumSparseStorage.Reversible
open StructPort.Route (Layer)
open private QuantumSparseStorage.SlotGates.xorAt from SecurityProofs.Quantum.SparseSlotAccess
open Physical.Suffix
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n m a u k z : ℕ}

def equal (b : Bits m) : List (Fin m) → Expr (Fin m)
  | [] => .bit true
  | i::is => .lut (fun x y q => decide (x = y) && q) (.var i) (.bit (b i)) (equal b is)

theorem equal_size (b : Bits m) (is : List (Fin m)) : (equal b is).size = is.length := by
  induction is <;> simp_all [equal,Expr.size]

theorem equal_eval (b x : Bits m) (is : List (Fin m)) :
    (equal b is).eval x = true ↔ ∀ i ∈ is, x i = b i := by
  induction is with
  | nil => simp [equal,Expr.eval]
  | cons j is ih =>
    cases hx : x j <;> cases hb : b j <;> simp [equal,Expr.eval,ih,hx,hb]

def encode (b : Bits m) : Fin (1+m) → Expr (Fin m) :=
  Fin.addCases
    (fun _ => .lut (fun t _ _ => !t) (equal b (List.finRange m)) (.bit false) (.bit false))
    (fun i => .lut (fun x y _ => x ^^ y) (.bit (b i)) (.var i) (.bit false))

theorem cost_encode (b : Bits m) : layerCost (encode b) = 5*m+3 := by
  unfold layerCost
  rw [Fin.sum_univ_add]
  simp [clean_cost,encode,Expr.size,equal_size]
  omega

theorem encode_eval (b x : Field p) :
    (fun i => (encode (bytes _ b) i).eval (bytes _ x)) = stamp b x := by
  have flag : (equal (bytes _ b) (List.finRange (8*p.secBytes))).eval (bytes _ x) = true ↔
      x = b := by
    rw [equal_eval,←(bytes _).injective.eq_iff (a:=x) (b:=b)]
    simp only [List.mem_finRange,forall_true_left,funext_iff]
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    apply Bool.eq_iff_iff.mpr
    simp only [encode,Fin.addCases_left,Expr.eval,stamp,low,decide_eq_true_eq]
    rw [Bool.not_eq_true',←Bool.not_eq_true,flag]
  · intro j
    simp only [encode,Fin.addCases_right,Expr.eval,stamp,high]
    rfl

def reindex (p : Profile) (x : Bits (p.secBytes*8)) : Bits (8*p.secBytes) :=
  fun i => x (Fin.cast (Nat.mul_comm _ _) i)

theorem private_bytes (x : Field p) : reindex p (privateCode p x) = bytes _ x := by
  funext i
  have h : i.val < (Figure5Wire.field x).length := by rw [Figure5Wire.field_length]; exact i.isLt
  rw [reindex,StructPort.Measured.private_bits]
  simp only [Fin.val_cast,List.getElem?_eq_getElem h,Option.getD_some]
  rfl

abbrev tmp (m : ℕ) := 3*(5*m+3)+2
abbrev prefixSize (m n : ℕ) := m+((1+m)+(tmp m+n))

def inputs (x : Bits m) (y : Bits (1+m)) (src : Bits n) : Bits (prefixSize m n) :=
  concat (x,concat (y,concat (BitRecord.zero (tmp m),src)))

def layer (b : Bits m) (n z : ℕ) : Layer (encode b) (prefixSize m n+z) (5*m+3) where
  src i := Fin.castAdd z (Fin.castAdd _ i)
  dst i := Fin.castAdd z (Fin.natAdd m (Fin.castAdd _ i))
  tmp i := Fin.castAdd z (Fin.natAdd m (Fin.natAdd (1+m) (Fin.castAdd n i)))
  apart := by intro i j; simp [Physical.Suffix.ne]
  away := by intro i j; simp [Physical.Suffix.ne]
  far := by intro i j; simp [Physical.Suffix.ne]
  inj := by intro i j eq; simpa using eq
  bound := (cost_encode b).le

theorem replace_high (x : Bits n) (r : Bits k) (i : Fin k) (b : Bool) :
    Function.update (concat (x,r)) (Fin.natAdd n i) b =
      concat (x,Function.update r i b) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro l
    rw [Function.update_of_ne (Physical.Suffix.ne l i), low, low]
  · intro l
    by_cases h : l = i
    · subst l; simp [high]
    have e : Fin.natAdd n l ≠ Fin.natAdd n i := by simpa
    rw [Function.update_of_ne e,high,high,Function.update_of_ne h]

abbrev suffixSize (m a u k : ℕ) := 1+(m+(a+(u+k)))+1

def load (p : Profile) (b : Bits m) (n a u k : ℕ) :
    List (Op p (width (prefixSize m n) m a u k)) :=
  ((layer b n (suffixSize m a u k)).emit (Header p)).map Op.localGate

theorem load_budget (p : Profile) (b : Bits m) (n a u k fee : ℕ) :
    (load p b n a u k).length ≤ 78*(5*m+3) ∧
    blockPhysical fee (load p b n a u k) ≤ 78*(5*m+3)+1 := by
  have v := (layer b n (suffixSize m a u k)).budget (Header p) (portWidth p)
  rw [cost_encode] at v
  rw [load,List.length_map,physical_eq]
  exact ⟨v.1,Nat.add_le_add_right v.2 1⟩

theorem load_pull (h : Tape p) (T : Table p) (r : Header p) (b x : Field p)
    (src : Bits n) (l y : Bits (1+8*p.secBytes)) (t : Bits a) (v : Bits u) (k : ℕ)
    (ψ : State (Register p (width (prefixSize (8*p.secBytes) n) (8*p.secBytes) a u k))) :
    gate h T (block (load p (bytes _ b) n a u k)) ψ
      (place r (inputs (bytes _ x) (QROM.wordXor y (stamp b x)) src) l t v k) =
    ψ (place r (inputs (bytes _ x) y src) l t v k) := by
  let E := fun z => place r (inputs (bytes _ x) z src) l t v k
  let L := layer (bytes _ b) n (suffixSize (8*p.secBytes) a u k)
  have g := L.action (bytes _ x) E
    (by intro y; funext i; simp only [L,E,layer,place,inputs,Function.comp_apply,low])
    (by intro y i; simp only [L,E,layer,place,inputs,high,low,BitRecord.zero])
    (by
      intro y j b
      simp only [L,E,layer,place,inputs,Physical.HeaderGate.put,low,high,
        Physical.Suffix.replace,replace_high]) y ψ
  rw [copied_eval,encode_eval] at g
  rw [load,block_eq]
  exact g

def diagram (m n : ℕ) : BitRecord.Format (prefixSize m n) (1+m) :=
  fun i => .inr (Fin.natAdd m (Fin.castAdd _ i))

theorem diagram_eval (x : Bits m) (y : Bits (1+m)) (s : Bits n) :
    BitRecord.render (diagram m n) (inputs x y s) = y := by
  funext i
  simp only [BitRecord.render,Function.comp_apply,diagram,Sum.elim_inr,inputs,low,high]

def circuit (p : Profile) (b : Bits m) (n a u : ℕ) (hk : BitRecord.aux (1+m) ≤ k) :=
  load p b n a u k ++ (gates p a u (diagram m n) hk ++ load p b n a u k)

theorem run (h : Tape p) (T : Table p) (r : Header p) (b x l : Field p)
    (src : Bits n) (t : Bits a) (v : Bits u) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k)
    (ψ : State (Register p (width (prefixSize (8*p.secBytes) n) (8*p.secBytes) a u k))) :
    let q := inputs (bytes _ x) (BitRecord.zero _) src
    gate h T (block (circuit p (bytes _ b) n a u hk)) ψ (place r q (stamp b l) t v k) =
      ψ (place r q (stamp b (Equiv.swap b x l)) t v k) := by
  intro q
  let A := gate h T (block (load p (bytes _ b) n a u k))
  let B := gate h T (block (gates p a u (diagram (8*p.secBytes) n) hk))
  have load₁ := load_pull h T r b x src (stamp b (Equiv.swap b x l)) (BitRecord.zero _) t v k ψ
  have move := field_pull h T r (inputs (bytes _ x) (stamp b x) src) b x l t v
    (diagram _ n) (diagram_eval ..) hk (A ψ)
  have load₂ := load_pull h T r b x src (stamp b l) (stamp b x) t v k (B (A ψ))
  have self : QROM.wordXor (stamp b x) (stamp b x) = BitRecord.zero _ := by
    funext i; simp [QROM.wordXor,BitRecord.zero]
  have clear : QROM.wordXor (BitRecord.zero _) (stamp b x) = stamp b x := by
    funext i; simp [QROM.wordXor,BitRecord.zero]
  rw [self] at load₂
  rw [clear] at load₁
  rw [circuit,Physical.HeaderGate.concat_gate,Physical.HeaderGate.concat_gate]
  exact load₂.trans (move.trans load₁)

theorem private_run (h : Tape p) (T : Table p) (r : Header p) (b x l : Field p)
    (src : Bits n) (t : Bits a) (v : Bits u) (hk : BitRecord.aux (1+8*p.secBytes) ≤ k)
    (ψ : State (Register p (width (prefixSize (8*p.secBytes) n) (8*p.secBytes) a u k))) :
    let q := inputs (reindex p (privateCode p x)) (BitRecord.zero _) src
    gate h T (block (circuit p (bytes _ b) n a u hk)) ψ (place r q (stamp b l) t v k) =
      ψ (place r q (stamp b (Equiv.swap b x l)) t v k) := by
  rw [private_bytes]
  exact run h T r b x l src t v hk ψ

def price (m : ℕ) := 2*(78*(5*m+3)) + BitRecord.gateBound (1+m)

theorem budget (p : Profile) (b : Bits m) (n a u fee : ℕ)
    (hk : BitRecord.aux (1+m) ≤ k) :
    (circuit p b n a u hk).length ≤ price m ∧
    blockPhysical fee (circuit p b n a u hk) ≤ price m + 1 := by
  have first := load_budget p b n a u k fee
  have second := resources p a u (diagram m n) hk fee
  simp only [circuit,price,List.length_append,blockPhysical,List.map_append,List.sum_append]
  unfold blockPhysical at first second
  omega

theorem wires (m n a u k : ℕ) :
    width (prefixSize m n) m a u k = width n m a u k + (17*m+12) := by
  unfold width prefixSize tmp
  omega

end
end Frodo.Security.SeedOnly.UniformGate.SynthField.Operand
