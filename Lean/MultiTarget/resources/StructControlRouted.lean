import StructControlSelect

/-! The local-gate component of adaptive dispatch. The same tape works
for all cursors, skips, reply strings and superpositions thereof. The
other dispatch components (queries and observations) have separate passes. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind Simulation
open Frodo.KEM (Profile)
open Physical HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H I : Type} {n w u k : ℕ}

open Source Source.Adaptive Source.Adaptive.Compact
open Physical.HeaderGate


def localPart : Source.Adaptive.Command p w u → Unitary (Wires p w)
  | .gate g => localGate g
  | _ => LinearIsometryEquiv.refl ℂ _

def active (r : Cursors p w u) : Opcode p → Bool
  | .load i => r.reply i
  | _ => true

def flag : Opcode p → Socket p w u
  | .load i => (.live (.reply i),false)
  | _ => (.zero,true)

theorem semantics (r : Cursors p w u) (op : Opcode p) :
    localPart (dispatch r op) =
      if !r.skip then
        if active r op then runWork (work op r.target r.left r.right)
        else LinearIsometryEquiv.refl ℂ _
      else LinearIsometryEquiv.refl ℂ _ := by
  by_cases sk : r.skip
  · simp [dispatch,sk,localPart]
  · cases op <;> simp [dispatch,sk,active,work,runWork,localPart]
    case load i => by_cases h : r.reply i <;> simp [h]

def place (v : Bits k) (x : Wires p w) := blank (blank (pad (route v x)))

theorem place_inj (v : Bits k) : Function.Injective (place (p:=p) (w:=w) v) :=
  blank_inj.comp (blank_inj.comp (blank_inj.comp
    (blank_inj.comp (blank_inj.comp (route_injective p w v)))))

variable (d : Bank p w u k)

def routed (op : Opcode p) :=
  guarded (atBit (shift (d.live (.live .skip,true))))
    (guarded (shift (d.live (flag op)))
      (select d (fun i a b => cells d (work op i a b))))

def limit (p : Profile) (w : ℕ) :=
  15 * (15 * stepCost w (stepCost w (stepCost w (17 * Translate.spill p + 15))) + 2) + 2

theorem len_routed (op : Opcode p) : (routed d op).length ≤ limit p w := by
  unfold routed limit
  refine (len_guarded _ _).trans (Nat.add_le_add_right ?_ _)
  refine Nat.mul_le_mul_left _ ((len_guarded _ _).trans (Nat.add_le_add_right ?_ _))
  exact Nat.mul_le_mul_left _ (len_select d (fun _ _ _ => len_cells d _))

variable (h : PrivateCoins.Tape p) (T : Table p)
include h T in
theorem routed_ok {r : Cursors p w u} {v : Bits k} (ready : Ready d r v) (op : Opcode p) :
    Along (place v) (localPart (dispatch r op)) (chain (routed d op)) := by
  have sel := select_ok d ready (fun i a b => cells_ok d h T ready (work op i a b))
  have pull (x : Wires p w) : (pad (route v x)).2 (shift (d.live (flag op))) = active r op := by
    rw [pad_shift]
    have z : (route v x).2 (d.live (.zero,true)) = true := (Suffix.high _ _ _).trans ready.high
    cases op <;> try exact z
    case load i => rw [flag,ready.lookup,Bool.xor_false]; rfl
  have load := guarded_ok sel pull
  rw [semantics]
  exact guarded_ok load (c:=atBit (shift (d.live (.live .skip,true)))) (b:=!r.skip) (by
    intro x
    simp only [Function.comp_apply,blank,source,pad_shift,ready.lookup,Bool.xor_true]
    rfl)

theorem parsed_routed {r : Cursors p w u} {v : Bits k} (ready : Ready d r v) (op : Opcode p) :
    Along (place v) (localPart (dispatch r op))
      (Assembly.gate h T (parse (Translate.width p w+k+9) (tokens (routed d op))).boot) := by
  rw [parsed]
  exact routed_ok d h T ready op

def Columns [Fintype I] [Fintype H] (e : I → H) (U : Unitary I) (V : Unitary H) :=
  ∀ x : I, V (EuclideanSpace.single (e x) 1) =
    ∑ y : I, EuclideanSpace.single (e y) (U (EuclideanSpace.single x 1) y)

theorem routed_column {r : Cursors p w u} {v : Bits k} (ready : Ready d r v) (op : Opcode p) :
    Columns (place v) (localPart (dispatch r op))
      (Assembly.gate h T (parse (Translate.width p w+k+9) (tokens (routed d op))).boot) :=
  (parsed_routed d h T ready op).column (place_inj v)

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
