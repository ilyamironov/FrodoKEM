import WideReadCost

/-! One static query stage and one static decision stage. The same wiring
is used for disabled instructions and both kinds of probe. -/
namespace Frodo.Security.SeedOnly.UniformGate.WideRead
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix QuantumSparseStorage.SlotGates
open PackedDetector (A F)
open BitRecord.Reply.Digest (bank)
open NormalForm.BitCircuit
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 600
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}

open Hardware Structural.Control StructPort.Route
variable (z : Packet p u c)

abbrev Room (w : ℕ) := Fin (A p) ⊕ (query p w u).Room ⊕ (check z w).Room
abbrev Layout (w n : ℕ) := Wiring (Pin p w u) Unit (Room z w) n

def width (w : ℕ) := pinCount p w u + (A p + ((query p w u).bits + (check z w).bits))

def place (w : ℕ) : Layout z w (width z w + 1) := by
  letI := (query p w u).finite
  letI := (query p w u).rank
  letI := (check z w).finite
  letI := (check z w).rank
  let e : Pin p w u ⊕ Room z w ≃ Fin (width z w) :=
    (Rank.enum _).symm.trans (finCongr (by
      rw [Fintype.card_sum,count,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]; rfl))
  exact {
    src := ⟨fun i => (e (.inl i)).castSucc, fun _ _ h =>
      Sum.inl.inj (e.injective (Fin.castSucc_injective _ h))⟩
    dst := ⟨fun _ => Fin.last _,fun _ _ _ => Subsingleton.elim _ _⟩
    tmp := ⟨fun i => (e (.inr i)).castSucc, fun _ _ h =>
      Sum.inr.inj (e.injective (Fin.castSucc_injective _ h))⟩
    apart := fun _ _ => Fin.castSucc_ne_last _
    far := fun _ _ => Ne.symm (Fin.castSucc_ne_last _)
    away := fun _ _ h => by cases e.injective (Fin.castSucc_injective _ h) }

variable {z} (d : Layout z w n)

def first : Wiring (Pin p w u) (Fin (A p)) (query p w u).Room n where
  src := d.src
  dst := ⟨fun j => d.tmp (.inl j),fun _ _ h => Sum.inl.inj (d.tmp.injective h)⟩
  tmp := ⟨fun j => d.tmp (.inr (.inl j)),fun _ _ h =>
    Sum.inl.inj (Sum.inr.inj (d.tmp.injective h))⟩
  apart := fun _ i => d.away i _
  away := fun i _ => d.away i _
  far := fun _ _ h => by cases d.tmp.injective h

def second : Wiring (Pin p w u) Unit (check z w).Room n where
  src := d.src
  dst := d.dst
  tmp := ⟨fun j => d.tmp (.inr (.inr j)),fun _ _ h =>
    Sum.inr.inj (Sum.inr.inj (d.tmp.injective h))⟩
  apart := d.apart
  away := fun i _ => d.away i _
  far := fun i _ => d.far i _

def bus : WidePort.Bus p n where
  addr := (first d).dst
  reply := ⟨fun j => d.src (replyPin j),
    fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (d.src.injective h)))⟩
  apart := fun _ _ => Ne.symm (d.away _ _)

def prefixOps : List (Op p n) :=
  ((query p w u).emit (first d) (Header p)).map Op.localGate

def suffixOps : List (Op p n) :=
  ((check z w).emit (second d) (Header p)).map Op.localGate

variable (h : Tape p) (T : Table p) (x : Packed.Decision p w u)
    (l r : Bool) (b : Bits (w+1)) (s : Register p n)

def issued := Hardware.add (bus d).addr s (privateAddr p (key z h x))

def received := Hardware.store (bus d).reply (issued d h x s) (answer z h x)

def sent := pins z h T x (fun _ => false) l r b

theorem issue_ok (clean : ∀ i, s.2 (d.tmp i) = false)
    (input : s.2 ∘ d.src = sent (z:=z) h T x l r b) :
    Fetch.Pull h T (prefixOps d) s (issued d h x s) := by
  intro ψ
  have eq := (query p w u).ok (first d) s (fun i => clean (.inr (.inl i))) ψ
  have he : Hardware.eval (address (p:=p) (w:=w) (u:=u)) (s.2 ∘ (first d).src) =
      privateAddr p (key z h x) := by
    change Hardware.eval _ (s.2 ∘ d.src) = _
    rw [input]
    exact funext (address_ok z h T x _ l r b)
  rw [he] at eq
  rw [prefixOps,block_eq]
  exact eq

theorem issued_addr (clean : ∀ i, s.2 (d.tmp i) = false) :
    (issued d h x s).2 ∘ (bus d).addr = privateAddr p (key z h x) :=
  clear_read _ s _ fun j => clean (.inl j)

theorem issued_src : (issued d h x s).2 ∘ d.src = s.2 ∘ d.src :=
  read_away (bus d).addr d.src (fun _ i => d.away i _) s _

theorem query_ok (clean : ∀ i, s.2 (d.tmp i) = false)
    (input : s.2 ∘ d.src = sent (z:=z) h T x l r b) (ψ : State (Register p n)) :
    WidePort.tapeGate (bus d) h ψ (received d h x s) = ψ (issued d h x s) := by
  apply WidePort.tape_pull (bus d) h (issued d h x s) (received d h x s) (key z h x)
    (congrFun (issued_addr d h x s clean)) rfl
  · intro i
    have e := congrFun ((issued_src d h x s).trans input) (replyPin i)
    change (issued d h x s).2 ((bus d).reply i) = false at e
    rw [received,here,e,Bool.false_xor]
    rfl
  · intro j hj; exact other _ _ _ j hj

theorem private_ok {q : ℕ} (coin : Coins p q) (hc : h = PrivateCoins.eval coin) (clean : ∀ i, s.2 (d.tmp i) = false)
    (input : s.2 ∘ d.src = sent (z:=z) h T x l r b) (ψ : State (Register p n)) :
    WidePort.privateGate (bus d) coin ψ (received d h x s) = ψ (issued d h x s) := by
  subst h
  apply WidePort.private_pull (bus d) coin (issued d (PrivateCoins.eval coin) x s) (received d (PrivateCoins.eval coin) x s) (key z (PrivateCoins.eval coin) x)
    (congrFun (issued_addr d (PrivateCoins.eval coin) x s clean)) rfl
  · intro i
    have e := congrFun ((issued_src d (PrivateCoins.eval coin) x s).trans input) (replyPin i)
    change (issued d (PrivateCoins.eval coin) x s).2 ((bus d).reply i) = false at e
    rw [received,here,e,Bool.false_xor]
    rfl
  · intro j hj; exact other _ _ _ j hj

theorem signals (input : s.2 ∘ d.src = sent (z:=z) h T x l r b) :
    (received d h x s).2 ∘ d.src = chosen z h T l r b x := by
  have e := (issued_src d h x s).trans input
  funext j
  rcases j with j|j|j|j|j|j
  all_goals try exact here (bus d).reply (issued d h x s) (answer z h x) j
  all_goals
    unfold received
    rw [Function.comp_apply,other]
    · exact congrFun e _
    · intro k hk
      have bad := d.src.injective hk
      simp [replyPin] at bad

theorem preserved (j : Fin n) (hs : ∀ i, d.src i ≠ j) (ha : ∀ i, (bus d).addr i ≠ j) :
    (received d h x s).2 j = s.2 j := by
  rw [received,other _ _ _ _ (fun i => hs (replyPin i)),issued,Hardware.add,other _ _ _ _ ha]

theorem test_ok (clean : ∀ i, s.2 (d.tmp i) = false)
    (input : s.2 ∘ d.src = sent (z:=z) h T x l r b) :
    Fetch.Pull h T (suffixOps d) (received d h x s)
      (Hardware.add d.dst (received d h x s)
        (fun _ => (detector z).eval (chosen z h T l r b x))) := by
  intro ψ
  have free (i) : (received d h x s).2 ((second d).tmp i) = false := by
    change (received d h x s).2 (d.tmp (.inr (.inr i))) = false
    rw [preserved d h x s _ (fun j => d.away j _)]
    · exact clean _
    · exact fun _ h => by cases d.tmp.injective h
  have eq := (check z w).ok (second d) (received d h x s) free ψ
  have he := signals d h T x l r b s input
  change _ ∘ (second d).src = _ at he
  rw [he] at eq
  rw [suffixOps,block_eq]
  exact eq

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
