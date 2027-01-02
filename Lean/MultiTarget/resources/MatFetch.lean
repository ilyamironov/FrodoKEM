import MatLoad
import QAssembler

/-! Single-port implementation of one bit of an oracle response. The
swap control is restored, as are both headers. The only net change is
an XOR into the specified work wire. The answer is read by a single CNOT. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Rewind
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open PrivateCoins Assembly RewindAmplify
open GHS25.Selector QROM
namespace Fetch
variable {a : ℕ} {h : Tape p} {T : Table p}

def Pull (h : Tape p) (T : Table p) (gs : List (Op p w)) (x y : Register p w) : Prop :=
  ∀ ψ, Assembly.gate h T (block gs) ψ y = ψ x

theorem chain (g r : List (Op p w)) (ψ : State (Register p w)) :
    Assembly.gate h T (block (g ++ r)) ψ =
    Assembly.gate h T (block r) (Assembly.gate h T (block g) ψ) := by
  induction g generalizing ψ with
  | nil => rfl
  | cons a g ih => exact ih _

theorem Pull.next {x y z : Register p w} {g r : List (Op p w)}
    (f : Pull h T g x y) (d : Pull h T r y z) : Pull h T (g++r) x z := by
  intro ψ
  rw [chain,d,f]

def ask (r : Header p) (c : Fin w) : List (Op p w) :=
  [.localGate (.x c),.localGate (.swap (initial p 0).1 r c),.localGate (.x c)]

theorem ask_move (r y : Header p) (c : Fin w) (x : Bits w) (hx : x c = false) :
    Pull h T (ask r c) (y,x) (Equiv.swap (initial p 0).1 r y,x) := by
  intro ψ
  change ψ (Local.toggle c (fun _ => true) (Local.swapHeader (initial p 0).1 r c
    (Equiv.swap (initial p 0).1 r y,Local.flip c x))) = _
  have on : Local.flip c x c = true := by simp [Local.flip,hx]
  simp [Local.swapHeader,Local.toggle,on]
  have inv {d : DecidableEq (Header p)} (e : DecidableEq (Header p)) :
      @Equiv.swap _ d (initial p 0).1 r (@Equiv.swap _ e (initial p 0).1 r y) = y := by
    rw [Subsingleton.elim e d]; simp
  exact congrArg (fun s => ψ (s,x)) (inv _)

def reads (i : Fin w) (ys : List (Header p)) : List (Op p w) :=
  ys.map fun s => .localGate (.read s i)

theorem reads_ok (i : Fin w) (ys : List (Header p)) (nd : ys.Nodup)
    (r : Header p) (x : Bits w) :
    Pull h T (reads i ys) (r,x) (r,if r ∈ ys then Local.flip i x else x) := by
  induction ys generalizing x with
  | nil => simp [Pull,reads]; intros; rfl
  | cons s ys ih =>
    rw [List.nodup_cons] at nd
    suffices Pull h T ([.localGate (.read s i)] ++ reads i ys) (r,x)
        (r,if r ∈ s::ys then Local.flip i x else x) from this
    have one : Pull h T [.localGate (.read s i)] (r,x) (r,if r = s then Local.flip i x else x) := by
      intro ψ
      change ψ (Local.toggle i (fun z => @decide (z.1 = s) (Classical.typeDecidableEq _ _ _)) (r,if r = s then Local.flip i x else x)) = _
      by_cases hr : r = s <;> simp [Local.toggle,hr]
    have many := one.next (ih nd.2 _)
    by_cases hr : r = s
    · subst r
      simpa [nd.1] using many
    · simpa [hr] using many

/-- One CNOT on an actual answer wire, including dirty work inputs. -/
def capture (i : Fin w) (j : ReplyPin p) : List (Op p w) := [.tap j i]

theorem capture_ok (i : Fin w) (j : ReplyPin p) (r : Header p) (x : Bits w) :
    Pull h T (capture i j) (r,x) (r,if ReplyPin.get r j then Local.flip i x else x) := by
  intro ψ
  change ψ (Local.toggle i (fun z => ReplyPin.get z.1 j)
    (r,if ReplyPin.get r j then Local.flip i x else x)) = _
  cases b : ReplyPin.get r j <;> simp [Local.toggle,b]

def run (c i : Fin w) (q : Op p w) (r : Header p) (f : ReplyPin p) :=
  ask r c ++ [q] ++ capture i f ++ [q] ++ ask r c

theorem run_ok (c i : Fin w) (ne : c ≠ i) (q : Op p w) (r s : Header p)
    (f : ReplyPin p) (x : Bits w) (hx : x c = false)
    (read : ∀ y, Pull h T [q] (r,y) (s,y)) (erase : ∀ y, Pull h T [q] (s,y) (r,y)) :
    Pull h T (run c i q r f) ((initial p 0).1,x)
      ((initial p 0).1,if ReplyPin.get s f then Local.flip i x else x) := by
  have start := ask_move (h:=h) (T:=T) r (initial p 0).1 c x hx
  rw [Equiv.swap_apply_left] at start
  have stop := ask_move (h:=h) (T:=T) r r c (if ReplyPin.get s f then Local.flip i x else x)
    (by split <;> simp [Local.flip,ne,hx])
  rw [Equiv.swap_apply_right] at stop
  exact ((((start.next (read x)).next (capture_ok i f s x)).next (erase _)).next stop)

end Fetch
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
