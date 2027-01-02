import AddressInstance
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open Physical.HeaderGate
attribute [local irreducible] Bridge.exchange
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}

/-! XOR conjugation changes the clean work-word encoding without changing
the represented program. Its two sweeps contain only single-wire X gates. -/
namespace Mask
def sweep (p : Profile) (js : List (Fin n)) : List (Instr p n) :=
  js.map fun i => .legacy (.localGate (.x i))

def word (js : List (Fin n)) : Bits n := fun i => decide (i ∈ js)
def selected (v : Bits n) := (List.finRange n).filter v
def code (p : Profile) (v : Bits n) := sweep p (selected v)

theorem xor (js : List (Fin n)) (nd : js.Nodup) (h : Tape p) (T : Table p)
    (ψ : State (Space p n)) (m : Bus p) (d : Header p) (x : Bits n) :
    gate h T (run (sweep p js)) ψ (m,d,x) = ψ (m,d,QROM.wordXor x (word js)) := by
  induction js generalizing ψ with
  | nil =>
    have eq : QROM.wordXor x (word []) = x := by funext i; simp [word,QROM.wordXor]
    rw [eq]
    rfl
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    have aux : QROM.wordXor x (word (i::is)) = Local.flip i (QROM.wordXor x (word is)) := by
      funext j
      by_cases he : j = i
      · subst j
        simp [QROM.wordXor,Local.flip,word,hi]
      · simp [QROM.wordXor,Local.flip,word,he]
    let op : Instr p n := .legacy (.localGate (.x i))
    change gate h T (run (sweep p is)) (gate h T op.lower ψ) (m,d,x) = _
    rw [ih hn,aux]
    rfl

theorem compile_code (v : Bits n) (c : Coins p q) :
    compile c (code p v) = (run (code p v)).lower (PrivateCoins.eval c) := by
  have aux (js : List (Fin n)) : compile c (sweep p js) =
      (run (sweep p js)).lower (PrivateCoins.eval c) := by
    induction js with
    | nil => rfl
    | cons i is ih =>
      change compile c (.legacy (.localGate (.x i)) :: sweep p is) = _
      rw [compile,ih]
      rfl
  exact aux _

theorem applied (v : Bits n) (h : Tape p) (T : Table p)
    (ψ : State (Space p n)) (m : Bus p) (d : Header p) (x : Bits n) :
    gate h T (run (code p v)) ψ (m,d,x) = ψ (m,d,QROM.wordXor x v) := by
  have eq : word (selected v) = v := by funext i; simp [word,selected]
  rw [code,xor (selected v) ((List.nodup_finRange _).filter _),eq]

theorem costs (v : Bits n) (p : Profile) (q : ℕ) :
    charge q (code p v) = (code p v).length ∧ (code p v).length ≤ n := by
  have aux (js : List (Fin n)) : charge q (sweep p js) = (sweep p js).length := by
    induction js with
    | nil => rfl
    | cons i is ih =>
      change 1 + charge q (sweep p is) = (sweep p is).length + 1
      rw [ih,Nat.add_comm]
  refine ⟨aux _,?_⟩
  rw [code,sweep,List.length_map]
  exact (List.length_filter_le _ _).trans List.length_finRange.le

variable [Fintype I] {work : I → Bits n} {a : Program p I}
def shifted (work : I → Bits n) (v : Bits n) (i : I) := QROM.wordXor (work i) v

theorem conjugate (v : Bits n) (h : Tape p) (T : Table p) {U : Unitary I}
    {V : Unitary (Space p n)} (ok : Along (Bridge.embed work) U V) :
    let X := gate h T (run (code p v))
    Along (Bridge.embed (shifted work v)) U ((X.trans V).trans X) := by
  intro X s t eq i
  change gate h T (run (code p v)) (V (X t)) (empty p,(initial p 0).1,shifted work v i) = _
  rw [applied,shifted,QROM.wordXor_cancel]
  apply ok s (X t)
  intro j
  change gate h T (run (code p v)) t (empty p,(initial p 0).1,work j) = _
  rw [applied]
  exact eq j

def transport (v : Bits n) (x : Fragment (Bridge.embed work) a) :
    Fragment (Bridge.embed (shifted work v)) a where
  code := code p v ++ x.code ++ code p v
  logical h T := by
    rw [run_append,run_append]
    exact conjugate v h T (x.logical h T)
  physical c T := by
    rw [compile_append,compile_append,compile_code]
    exact conjugate v (PrivateCoins.eval c) T (x.physical c T)

theorem transport_cost (v : Bits n) (x : Fragment (Bridge.embed work) a) (q : ℕ) :
    charge q (transport v x).code ≤ charge q x.code + 2*n ∧
    (transport v x).code.length ≤ x.code.length + 2*n := by
  obtain ⟨eq,le⟩ := costs v p q
  simp only [transport,charge_append,eq,List.length_append]
  omega

end Mask
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
