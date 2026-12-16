import FO.Word
import FO.Reversible

/-!
# Reversible circuits for the local expressions

Each leaf uses one word of scratch. Each internal node uses a selector bit
and a result word in addition to both children. No scratch is discarded.
We update an arbitrary (possibly nonempty) target by exchanging the blank
word with the computed value, then uncompute all internal registers.
-/
noncomputable section
namespace FO.Poly.Word
open Rev
open scoped Classical

variable {M R : Type} {k : Kind}

def blank (M R : Type) : (k : Kind) → Payload M R k
  | .slot => none
  | .coin => none
  | .msg => none

namespace Mux

def Work (M R : Type) : Mux k → Type
  | .leaf _ => Payload M R k
  | .mux _ a b => (a.Work M R × b.Work M R) × Bool × Payload M R k

def start (M R : Type) : (s : Mux k) → s.Work M R
  | .leaf _ => blank M R k
  | .mux _ a b => ((a.start M R, b.start M R), false, blank M R k)

def out : (s : Mux k) → s.Work M R → Payload M R k
  | .leaf _, z => z
  | .mux _ _ _, z => z.2.2

/-- The only controls of this word swap are one Boolean flag and the top
result word of each child. -/
def select (M R : Type) (a b : Mux k) :
    Equiv.Perm ((a.Work M R × b.Work M R) × Bool × Payload M R k) :=
  controlled fun z => controlled fun bit =>
    Equiv.swap (blank M R k) (if bit then a.out z.1 else b.out z.2)

def compute (p : Compare M R) (u : Input M R) : (s : Mux k) → Gates (s.Work M R)
  | .leaf s => [Equiv.swap (blank M R k) (s.eval u)]
  | .mux t a b =>
    let yes := (a.compute p u).map (left (V:=b.Work M R))
    let no := (b.compute p u).map (right (U:=a.Work M R))
    (yes ++ no).map left ++
      [right (left (Equiv.swap false (t.eval p u))), select M R a b]

theorem compute_length (p : Compare M R) (u : Input M R) (s : Mux k) :
    (s.compute p u).length = s.cost := by
  induction s with
  | leaf => rfl
  | mux t a b ha hb =>
    change ((((a.compute p u).map (left (V:=b.Work M R))) ++
      ((b.compute p u).map (right (U:=a.Work M R)))).map left ++
        [right (left (Equiv.swap false (t.eval p u))), select M R a b]).length = _
    simp only [List.length_append, List.length_map, List.length_cons,
      List.length_nil, cost, ha, hb]
    omega

private lemma select_apply (a b : Mux k) (x : a.Work M R) (y : b.Work M R) (flag : Bool) :
    select M R a b ((x,y),flag,blank M R k) =
    ((x,y),flag,if flag then a.out x else b.out y) := by
  simp [select, controlled]

private lemma set_flag {X Y : Type} (x : X) (y : Y) (flag : Bool) :
    right (left (Equiv.swap false flag)) (x,false,y) = (x,flag,y) := by
  simp [right, left]

theorem compute_correct (p : Compare M R) (u : Input M R) (s : Mux k) :
    s.out (run (s.compute p u) (s.start M R)) = s.eval p u := by
  induction s with
  | leaf s => exact Equiv.swap_apply_left (blank M R k) (s.eval u)
  | mux t a b ha hb =>
    change (run ((((a.compute p u).map (left (V:=b.Work M R))) ++
      ((b.compute p u).map (right (U:=a.Work M R)))).map left ++
        [right (left (Equiv.swap false (t.eval p u))), select M R a b])
      ((a.start M R,b.start M R),false,blank M R k)).2.2 = _
    simp only [run_append, run_left, run_right, run_cons, run_nil,
      set_flag, select_apply, ha, hb, eval]

def update (p : Compare M R) (u : Input M R) (s : Mux k) :
    Gates (s.Work M R × Payload M R k) :=
  let f := (s.compute p u).map (left (V:=Payload M R k))
  f ++ [controlled (fun w => Equiv.swap (blank M R k) (s.out w))] ++ f.reverse.map Equiv.symm

theorem update_length (p : Compare M R) (u : Input M R) (s : Mux k) :
    (s.update p u).length = s.updateCost := by
  simp only [update, List.length_append, List.length_map, List.length_reverse,
    List.length_cons, List.length_nil, compute_length, updateCost]
  omega

theorem update_correct (p : Compare M R) (u : Input M R) (s : Mux k)
    (y : Payload M R k) :
    run (s.update p u) (s.start M R,y) =
      (s.start M R,Equiv.swap (blank M R k) (s.eval p u) y) := by
  let f := (s.compute p u).map (left (V:=Payload M R k))
  let w := run (s.compute p u) (s.start M R)
  let y' := Equiv.swap (blank M R k) (s.out w) y
  have h := run_inverse f (s.start M R,y')
  rw [show run f (s.start M R,y') = (w,y') from run_left _ _ _] at h
  rw [update, run_append, run_append, run_left, run_cons, run_nil, ← compute_correct p u s]
  exact h

end Mux
end FO.Poly.Word
