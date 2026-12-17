import TwoMarks
import TwoSwaps
import SecurityProofs.Quantum.RewindExtract

/-! Local reversible reply for the seed-only simulator. H holds every
retained control, including the extractor token. Only E is changed. -/
namespace Frodo.Security.QuantumPuncture.Rewind.ReplyLayer
open TwoMarks TwoSwaps
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

variable {J D C S M H E R : Type} [Fintype J] [Fintype H] [Fintype E]

structure Request (D C S M : Type) where
  tagD : D
  ct : C
  salt : S
  fallback : M
  token : Option (D × M × S)

/-- The simulator reads a prekey using the receiver's digest and the
submitted salt, even if a reversible register carries an arbitrary token. -/
def index (q : Request D C S M) :=
  q.token.map (fun a => (q.tagD,a.2.1,q.salt))

def finish (q : Request D C S M) (z : M) := (q.ct,q.salt,z)
def input (k : D × M × S → M) (q : Request D C S M) :=
  finish q (suffix k q.fallback (index q))

def labels (k : D × M × S → M) (req : H → Request D C S M)
    (i : H × E) : Labels D M S C := ⟨index (req i.1),some (input k (req i.1))⟩

def gate (req : H → Request D C S M) (put : H → M → Equiv.Perm E)
    (k : D × M × S → M) (f : C × S × M → M) : Unitary (H × E) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ({ toFun := fun x => (x.1,put x.1 (f (input k (req x.1))) x.2)
       invFun := fun x => (x.1,(put x.1 (f (input k (req x.1)))).symm x.2)
       left_inv := by rintro ⟨h,e⟩; simp
       right_inv := by rintro ⟨h,e⟩; simp } : Equiv.Perm (H × E))

def xs (dg : J → D) (s : J → S) (m : J → M) := fun j => (dg j,m j,s j)
def ys (body : J → C) (s : J → S) (v : J → M) := fun j => (body j,s j,v j)
def keys (code : J → Equiv.Perm M) (m : J → M) := fun j => code j (m j)

variable (dg : J → D) (body : J → C) (s : J → S) (code : J → Equiv.Perm M)
    (req : H → Request D C S M) (put : H → M → Equiv.Perm E)
    (k : D × M × S → M) (f : C × S × M → M)

def watch (prep : Unitary (H × E)) :=
  probe dg body s code (labels k req) prep (gate req put k f)

def changed (m v : J → M) (b : Bool) :=
  gate req put (Patch.patch (xs dg s m) k (keys code m))
    (if b then Patch.patch (ys body s (keys code m)) f v else f)

/-- The full unmarked subspace is preserved for both choices of the
challenge bit. The key destination can contain arbitrary data. -/
theorem agree (m v : J → M) (b : Bool) (prep : Unitary (H × E)) (ψ : State (H × E)) :
    let marked := ((watch dg body s code req put k f prep).layer m).marked
    gate req put k f (keep marked ψ) = changed dg body s code req put k f m v b (keep marked ψ) := by
  intro marked
  ext ⟨h,e⟩
  let k' := Patch.patch (xs dg s m) k (keys code m)
  let f' := if b then Patch.patch (ys body s (keys code m)) f v else f
  change keep marked ψ (h,(put h (f (input k (req h)))).symm e) =
    keep marked ψ (h,(put h (f' (input k' (req h)))).symm e)
  have mem (z : E) : (h,z) ∈ marked ↔
      (∃ j, index (req h) = some (xs dg s m j)) ∨
      (∃ j, some (input k (req h)) = some (ys body s (keys code m) j)) :=
    marked_iff dg body s code (labels k req) prep (gate req put k f) m (h,z)
  by_cases hm : (h,e) ∈ marked
  · have all (z : E) : (h,z) ∈ marked := (mem z).mpr ((mem e).mp hm)
    simp [keep,all]
  · have misses := not_or.mp (mt (mem e).mpr hm)
    have eq : f' (input k' (req h)) = f (input k (req h)) :=
      reply_off b (xs dg s m) (ys body s) k f (keys code m) v (req h).fallback
        (index (req h)) (finish (req h))
        (fun j e => misses.1 ⟨j,e⟩) (fun j e => misses.2 ⟨j,congrArg some e.symm⟩)
    rw [eq]

/-- Build a charged rewind layer from a common preparation and an
arbitrary output permutation, including an XOR key write. -/
def layer (m v : J → M) (b : Bool) (prep : Unitary (H × E)) : Layer (H × E) where
  prepare := prep
  reference := gate req put k f
  changed := changed dg body s code req put k f m v b
  marked := ((watch dg body s code req put k f prep).layer m).marked
  same := agree dg body s code req put k f m v b prep

theorem reference_eq (m v : J → M) (b : Bool) (prep : Unitary (H × E)) :
    referenceOnly (layer dg body s code req put k f m v b prep) =
      (watch dg body s code req put k f prep).layer m := rfl

end
end Frodo.Security.QuantumPuncture.Rewind.ReplyLayer
