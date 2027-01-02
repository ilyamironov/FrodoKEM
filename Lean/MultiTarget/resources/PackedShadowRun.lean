import PackedShadowTotal
import RouteEmbedRun

/-! A detector with an ordinary, blank physical query port. The complete
source register is an input on the low wires. The high wires hold the
digest bank, clean Bennett scratch, and the answer at the final position. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Source Adaptive Readout Physical.Suffix
open PackedDetector (A anyOf anyOf_eval anyOf_nodes)
open BitRecord.Reply.Digest (bank)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 270000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n : ℕ}

open StructPort.Route
abbrev fields (p : Profile) (u : ℕ) := u * PackedDetector.F p
variable (z : Packet p u c)
abbrev tmp (w : ℕ) := (total z w).nodes+1
abbrev width (w : ℕ) := raw p w + (fields p u + tmp z w)

def src (w : ℕ) : Pins p u w → Fin (width z w+1)
  | .inl i => Fin.castAdd (fields p u+(tmp z w+1)) i
  | .inr j => Fin.natAdd (raw p w) (Fin.castAdd (tmp z w+1) j)

def scratch (w : ℕ) (j : Fin (tmp z w)) : Fin (width z w+1) :=
  Fin.natAdd (raw p w) (Fin.natAdd (fields p u) (Fin.castSucc j))

theorem src_lt (a : Pins p u w) : (src z w a).val < raw p w + fields p u := by
  cases a <;> simp only [fields,src,Fin.val_castAdd,Fin.val_natAdd] <;> omega

theorem tmp_bounds (j : Fin (tmp z w)) :
    raw p w + fields p u ≤ (scratch z w j).val ∧ (scratch z w j).val < width z w := by
  simp only [scratch,Fin.val_natAdd,Fin.val_castSucc,width]
  omega

def place (w : ℕ) : (total z w).Layout (n:=width z w+1) where
  src := ⟨src z w,by
    rintro (i|i) (j|j) h <;> simp only [src] at h
    · have e := congrArg Fin.val h
      exact congrArg Sum.inl (Fin.ext e)
    · exact (Physical.Suffix.ne _ _ h).elim
    · exact (Physical.Suffix.ne _ _ h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))⟩
  dst := ⟨fun _ => Fin.last _,fun _ _ _ => Subsingleton.elim _ _⟩
  tmp := ⟨scratch z w,by
    intro i j h
    have e := congrArg Fin.val h
    simp only [scratch,Fin.val_natAdd,Fin.val_castSucc] at e
    exact Fin.ext (by omega)⟩
  apart := by
    intro _ i h
    have eq : (src z w i).val = width z w := congrArg Fin.val h
    have := src_lt z i
    unfold width at eq
    omega
  away := by
    intro i j h
    exact Nat.ne_of_lt (lt_of_lt_of_le (src_lt z i) (tmp_bounds z j).1) (congrArg Fin.val h)
  far := by
    intro _ j h
    exact Nat.ne_of_lt (tmp_bounds z j).2 (congrArg Fin.val h.symm)

def before (x : Register p w) : Register p (width z w+1) :=
  Fetch.view p (raw p w) (fields p u+tmp z w)
    (binary p w x,initial p _)

def ready (h : Tape p) (T : Table p) (x : Register p w) : Register p (width z w+1) :=
  Fetch.view p (raw p w) (fields p u+tmp z w) (binary p w x,
    Fetch.view p (fields p u) (tmp z w) (bank z.1.keys h T,initial p _))

theorem before_injective : Function.Injective (before (w:=w) z) := by
  intro x y h
  exact (binary p w).injective (congrArg Prod.fst ((Fetch.view p _ _).injective h))

def pre (w : ℕ) := BitSparse.Project.onBank (raw p w)
  (BitRecord.Reply.Digest.Rows.code z.1.keys (tmp z w))

def compute (w : ℕ) : Routed.Ops p (width z w) :=
  ((total z w).device.emit (place z w) (Header p)).map Op.localGate

def ops (w : ℕ) := pre z w ++ compute z w

variable (h : Tape p) (T : Table p) (x : Register p w)
theorem loaded :
    Fetch.Pull h T (pre z w) (before z x) (ready z h T x) :=
  BitSparse.Project.pull (binary p w x)
    (BitRecord.Reply.Digest.Rows.loaded z.1.keys h T (tmp z w))

theorem inputs : (ready z h T x).2 ∘ (place z w).src = values x (bank z.1.keys h T) := by
  let r := bank z.1.keys h T
  let o := (initial p (tmp z w+1)).2
  funext j
  change concat (binary p w x,concat (r,o)) (src z w j) = _
  cases j with
  | inl i => exact low _ _ i
  | inr i =>
    rw [src,high,low]
    rfl

theorem spare (i : Fin (tmp z w+1)) : (ready z h T x).2
    (Fin.natAdd (raw p w) (Fin.natAdd (fields p u) i)) = false := by
  change concat (binary p w x,concat (bank z.1.keys h T,(initial p (tmp z w+1)).2)) _ = _
  rw [high,high]
  rfl

theorem last_clear : (ready z h T x).2 (Fin.last _) = false := by
  have e : Fin.last (width z w) = Fin.natAdd (raw p w)
      (Fin.natAdd (fields p u) (Fin.last (tmp z w))) := by
    apply Fin.ext
    rfl
  rw [e,spare]

theorem run :
    let y := ready z h T x
    let b := (total z w).eval (values x (bank z.1.keys h T))
    Fetch.Pull h T (ops z w) (before z x)
      (y.1,Physical.HeaderGate.put y.2 (Fin.last _) b) := by
  intro y b
  refine (loaded z h T x).next ?_
  intro ψ
  have eq := (total z w).device.ok (place z w) y (fun j => spare z h T x (Fin.castSucc j)) ψ
  unfold y at eq
  rw [Bennett.Formula.put_unit,inputs] at eq
  rw [compute,Structural.Control.block_eq]
  exact eq

theorem output (y : Register p (width z w+1))
    (hy : prepared (Assembly.gate h T (block (ops z w))) (before z x) y ≠ 0) :
    y.2 (Fin.last _) = (total z w).eval (values x (bank z.1.keys h T)) := by
  rw [(run z h T x).start] at hy
  let r := ready z h T x
  let b := (total z w).eval (values x (bank z.1.keys h T))
  have eq : y = (r.1,Physical.HeaderGate.put r.2 (Fin.last _) b) := by
    by_contra ne
    unfold r b at ne
    exact hy (by simp [Loader.vector,ne])
  rw [eq]
  change Physical.HeaderGate.put (ready z h T x).2 _ _ _ = _
  rw [Physical.HeaderGate.put_here,last_clear,Bool.false_xor]

end
end Frodo.Security.SeedOnly.UniformGate.Shadow
