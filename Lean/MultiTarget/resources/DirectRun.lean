import DirectGates

/-! Direct gate lists with explicit record offsets. The length is linear in
the instruction count, independent of the number of measurement paths. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

open Physical
open Structural.Control (controlledH controlledH_apply chain block_eq)

variable (t : PrivateCoins.Tape p) (T : Table p)

theorem join (l r : List (Op p n)) :
    gate t T (block (l++r)) = (gate t T (block l)).trans (gate t T (block r)) := by
  apply LinearIsometryEquiv.ext
  intro v
  induction l generalizing v with
  | nil => rfl
  | cons g l ih => exact ih (gate t T g.lower v)

namespace Flow

def emit (p : Profile) (k : ℕ) : (a : Flow w) → (Fin a.count → Fin k) →
    List (Op p (Translate.width p w+k))
  | .finish _, _ => []
  | .apply g a, f => Suffix.push p k g :: emit p k a f
  | .observe i b a, f =>
    .localGate (readGate p i (f (0 : Fin (a.count+1)))) ::
    ((feed p i (f (0 : Fin (a.count+1))) b).map Op.localGate ++ emit p k a (fun j => f j.succ))

theorem emit_apply (p : Profile) (k : ℕ) (g : Command w) (a : Flow w)
    (f : Fin a.count → Fin k) :
    emit p k (.apply g a) f = Suffix.push p k g :: emit p k a f := rfl

theorem emit_observe (p : Profile) (k : ℕ) (i : Fin (w+1)) (b : Feedback) (a : Flow w)
    (f : Fin (a.count+1) → Fin k) :
    emit p k (.observe i b a) f = .localGate (readGate p i (f 0)) ::
      ((feed p i (f 0) b).map Op.localGate ++ emit p k a (fun j => f j.succ)) := rfl

theorem length (p : Profile) (k : ℕ) (a : Flow w) (f : Fin a.count → Fin k) :
    (emit p k a f).length ≤ 16*a.cost := by
  induction a with
  | finish => exact le_rfl
  | apply g a ih =>
    simp only [emit_apply p k g a f,List.length_cons,cost]
    have e := ih f
    omega
  | observe i b a ih =>
    have e := ih (fun j => f j.succ)
    have e' : (feed p i (f (0 : Fin (a.count+1))) b).length ≤ 15 := by
      cases b
      · exact le_rfl
      · exact Nat.le_of_lt (by decide : 1 < 15)
    rw [emit_observe p k i b a f,cost,List.length_cons,List.length_append,List.length_map]
    omega

theorem run (a : Flow w) {f : Fin a.count → Fin k} (r : Region f) :
    Paths.Computes (fun h => active (r.put h)) (a.paths T) (gate t T (block (a.emit p k f))) := by
  induction a with
  | finish i => exact Paths.plain _
  | apply g a ih =>
    exact Paths.before (fun h => work t T (r.put h) g) (ih r)
  | observe i b a ih =>
    change Fin (a.count+1) → Fin k at f
    let gs := (feed p i (f (0 : Fin (a.count+1))) b).map Op.localGate
    let head := (readGate p i (f (0 : Fin (a.count+1)))).run
    let v := gate t T (block (a.emit p k (fun j => f j.succ)))
    let u := gate t T (block gs)
    have run (bit : Bool) := ih (r.after bit)
    rw [paths,emit_observe p k i b a f]
    change Paths.Computes _ _ (head.trans (gate t T (block (gs ++ _))))
    rw [join]
    refine Paths.copy (read i) (readGate_ok r i) ?_
    intro bit
    have along (h : LogBits a.count) :
        Along (active ((r.after bit).put h))
          (if bit then meaning T (b.command i) else LinearIsometryEquiv.refl ℂ _) u := by
      intro s y eq x
      change gate t T (block gs) y _ = _
      dsimp only [gs]
      rw [block_eq,feed_ok i (f (0 : Fin (a.count+1))) b t T]
      erw [Region.atHead r bit h]
      cases bit
      · exact eq x
      · exact work t T _ _ s y eq x
    cases bit
    · intro s y hy h x
      apply run false s (u y) _ h x
      intro j z
      have step := along j (WithLp.toLp 2 (fun x => y (active ((r.after false).put j) x))) y
        (fun _ => rfl) z
      exact step.trans (hy j z)
    · exact Paths.before along (run true)

end Flow

end
end Frodo.Security.SeedOnly.UniformGate.Direct
