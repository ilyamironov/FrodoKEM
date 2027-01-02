import StructExprPrice
import StructPortTape

/-! Assemble a nonempty physical register directly, including when its
width is given as the cardinality of an allocated bank. No padding or new
instructions are introduced. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Simulation Structural.Control QuantumSparseStorage.SlotGates
open scoped Classical
noncomputable section
set_option maxHeartbeats 440000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n q a b c : ℕ}

def streamPos : {n : ℕ} → List (Op p n) → 0 < n → List (Token p)
  | 0, _, hn => False.elim ((Nat.lt_irrefl _) hn)
  | _+1, gs, _ => stream gs

def bootPos : {n : ℕ} → List (Token p) → 0 < n → Program p (Register p n)
  | 0, _, hn => False.elim ((Nat.lt_irrefl _) hn)
  | j+1, tok, _ => (parse j tok).boot

theorem parsePos (gs : List (Op p n)) (hn : 0 < n) :
    bootPos (streamPos gs hn) hn = block gs := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl _) hn)
  | succ j => exact parse_stream gs

theorem lenPos (gs : List (Op p n)) (hn : 0 < n) :
    (streamPos gs hn).length ≤ (3*n+6)*(gs.length+1) := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl _) hn)
  | succ j => exact (stream_length gs).trans (Nat.mul_le_mul_right _ (by omega))

theorem width_pos (q a b c : ℕ) : 0 < width q a b c := by rw [width_eq];omega

theorem streamPos_poly {w : ℕ → ℕ} (gs : ∀ i, List (Op p (w i))) (hn : ∀ i, 0 < w i)
    (hw : Poly w) (hg : Poly fun i => (gs i).length) :
    Poly fun i => (streamPos (gs i) (hn i)).length :=
  ((((Poly.const 3).mul hw).add (Poly.const 6)).mul (hg.add (Poly.const 1))).of_le
    fun i => lenPos (gs i) (hn i)

def pathTokens (p : Profile) (q a b c : ℕ) :=
  streamPos ((path (Header p) q a b c).map Op.localGate) (width_pos q a b c)

theorem parsed_path (h : Tape p) (T : Table p) (r : Header p) (u : Bits a) (v : Bits c)
    (t : TBits q a b) (s : PBits q a b) (ψ : State (Register p (width q a b c))) :
    let out := move u (t,s)
    gate h T (bootPos (pathTokens p q a b c) (width_pos q a b c)) ψ
      (label r u v out.1 out.2) = ψ (label r u v t s) := by
  intro out
  rw [pathTokens,parsePos,block_eq]
  exact path_action r u v t s ψ

theorem path_tokens_poly (p : Profile) {q a b c : ℕ → ℕ}
    (hq : Poly q) (ha : Poly a) (hb : Poly b) (hc : Poly c) :
    Poly fun i => (pathTokens p (q i) (a i) (b i) (c i)).length := by
  refine streamPos_poly (p:=p)
    (fun i => (path (Header p) (q i) (a i) (b i) (c i)).map Op.localGate)
    (fun i => width_pos _ _ _ _) (path_wires_poly hq ha hb hc) ?_
  simpa only [List.length_map] using path_length_poly (Header p) hq ha hb hc

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
