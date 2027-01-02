import PackedEvalJoin
import PackedShadowColumn

/-! The decision register, the per-user digest bank and one dynamic pre-key
reply suffice for an adaptive request. The reply is irrelevant on dirty
records without a selected derivation. -/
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

abbrev Pin (p : Profile) (w u : ℕ) :=
  Packed.EndPin p w u ⊕ Fin (u * PackedDetector.F p) ⊕ Fin (PackedDetector.F p) ⊕ Unit ⊕ Unit ⊕ Fin (w+1)
abbrev Gate (p : Profile) (w u : ℕ) := Expr (Pin p w u)

def lanePin : Pin p w u := .inr (.inr (.inr (.inl ())))
def dirtyPin : Pin p w u := .inr (.inr (.inr (.inr (.inl ()))))
def workPin (i : Fin (w+1)) : Pin p w u := .inr (.inr (.inr (.inr (.inr i))))
def replyPin (i : Fin (PackedDetector.F p)) : Pin p w u := .inr (.inr (.inl i))
def user (i : Fin u) : Pin p w u := .inl (.inr (.inr (.inl i)))
def latch (j : Position p) : Pin p w u := .inl (.inr (.inr (.inr (.inl j))))
def sel (j : Packed.AddrPin p) : Pin p w u := .inl (.inr (.inr (.inr (.inr j))))
def live : Pin p w u := sel (Record.L _ (0 : Fin 1))
def msg (j : Fin (8*p.secBytes)) : Pin p w u :=
  sel (Record.R 1 (Record.R (8*p.secBytes) (Record.L (8*p.saltBytes) j)))
def dg (i : Fin u) (j : Fin (PackedDetector.F p)) : Pin p w u := .inr (.inl (finProdFinEquiv (i,j)))

variable (z : Packet p u c) (h : Tape p) (T : Table p)
    (x : Packed.Decision p w u) (a : Bits (PackedDetector.F p)) (l r : Bool) (b : Bits (w+1))

def pins : Pin p w u → Bool :=
  Sum.elim (Packed.endBit x) (Sum.elim (bank z.1.keys h T) (Sum.elim a
    (Sum.elim (fun _ => l) (Sum.elim (fun _ => r) b))))

abbrev digest (i : Fin u) := h (.inl (z.1.keys i))

theorem dg_ok (i : Fin u) (j : Fin (PackedDetector.F p)) :
    pins z h T x a l r b (dg i j) = privateCode p (digest z h i) j := by
  simp only [pins,dg,Sum.elim_inr,Sum.elim_inl,bank,Function.comp_apply,
    BitRecord.Reply.Digest.pick,Equiv.symm_apply_apply,Fetch.bit,digest]

variable (i : Fin u) (ct : Cipher p) (v : Option (Derive p))
local notation "X" => pins z h T (Packed.Decision.request i ct v) a l r b

theorem live_ok : X live = v.isSome := by
  change Physical.optional (Physical.address p) v _ = _
  cases v <;> simp [Physical.optional,Record.L,concat]

theorem msg_ok (y : Derive p) (j : Fin (8*p.secBytes)) :
    pins z h T (.request i ct (some y)) a l r b (msg j) = bytes _ y.2.1 j := by
  change concat ((fun _ : Fin 1 => true),concat (bytes _ y.1,
    concat (bytes _ y.2.1,bytes _ y.2.2))) _ = _
  erw [Record.right,Record.right,Record.left]

theorem latch_ok (j : Position p) : X (latch j) = fill ct j := rfl

def equal {I : Type} (f g : Fin n → Expr I) :=
  eqBit (disj (fun j => Expr.lut (fun x y _ => x ^^ y) (f j) (g j) (.bit false))
    (List.finRange n)) false

theorem equal_ok {I : Type} (f g : Fin n → Expr I) (t : I → Bool) :
    (equal f g).eval t = true ↔ (fun j => (f j).eval t) = (fun j => (g j).eval t) := by
  rw [equal,eqBit,Expr.eval,decide_eq_true_eq,← Bool.not_eq_true,disj_eval]
  simp [Expr.eval,funext_iff]

theorem equal_size {I : Type} (f g : Fin n → Expr I)
    (hf : ∀ i, (f i).size = 0) (hg : ∀ i, (g i).size = 0) :
    (equal f g).size ≤ n*2+1 := by
  have le := disj_size (d:=1) (fun j => Expr.lut (fun x y _ => x ^^ y) (f j) (g j) (.bit false))
    (List.finRange n) (by intro j; simp [Expr.size,hf,hg])
  rw [List.length_finRange] at le
  simp only [equal,eqBit,Expr.size]
  omega

def digestEq (i j : Fin u) : Gate p w u :=
  equal (fun t => .var (dg i t)) (fun t => .var (dg j t))
def messageEq (m : Field p) : Gate p w u :=
  equal (fun t => .var (msg t)) (fun t => .bit (bytes _ m t))
def preEq (m : Field p) : Gate p w u :=
  equal (fun t => .var (replyPin t)) (fun t => .bit (privateCode p m t))
def cipherEq (d : Cipher p) : Gate p w u :=
  equal (fun t => .var (latch ((Compact.position p).symm t)))
    (fun t => .bit (fill d ((Compact.position p).symm t)))

def saltBit (s : Salt p) (j : Fin (p.saltBytes * 8)) :=
  let t := finProdFinEquiv.symm j
  (s.get t.1).toBitVec.getLsbD t.2

theorem saltBit_inj : Function.Injective (saltBit (p:=p)) := by
  intro s t eq
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrFun eq (finProdFinEquiv ((⟨i,hi⟩ : Fin p.saltBytes),(⟨j,hj⟩ : Fin 8)))
  simp only [saltBit,Equiv.symm_apply_apply] at e
  exact e

def saltWire (j : Fin (p.saltBytes * 8)) : Pin p w u :=
  latch (.inr (.inr (finProdFinEquiv.symm j)))
def saltEq (s : Salt p) : Gate p w u :=
  equal (fun j => .var (saltWire j)) (fun j => .bit (saltBit s j))

theorem saltEq_ok (s : Salt p) : (saltEq s).eval X = true ↔ ct.2 = s := by
  rw [saltEq,equal_ok]
  exact saltBit_inj.eq_iff

theorem digestEq_ok (j : Fin u) :
    (digestEq i j).eval X = true ↔ digest z h i = digest z h j := by
  rw [digestEq,equal_ok]
  simp only [Expr.eval,dg_ok]
  exact (privateCode p).injective.eq_iff

theorem messageEq_ok (m : Field p) (y : Derive p) :
    (messageEq m).eval (pins z h T (.request i ct (some y)) a l r b) = true ↔ y.2.1 = m := by
  rw [messageEq,equal_ok]
  simp only [Expr.eval,msg_ok]
  exact (bytes _).injective.eq_iff

theorem preEq_ok (m : Field p) : (preEq m).eval X = true ↔ a = privateCode p m := by
  rw [preEq,equal_ok]
  rfl

theorem cipherEq_ok (d : Cipher p) : (cipherEq d).eval X = true ↔ ct = d := by
  rw [cipherEq,equal_ok]
  simp only [Expr.eval,latch_ok]
  constructor
  · intro e
    apply Function.LeftInverse.injective (f:=fill) (g:=ciphertext) ciphertext_roundtrip
    funext j
    obtain ⟨j,rfl⟩ := (Compact.position p).symm.surjective j
    exact congrFun e j
  · intro e; rw [e]

end
end Frodo.Security.SeedOnly.UniformGate.WideRead
