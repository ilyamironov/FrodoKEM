import BitDigest

/-! A digest loader whose request order is the order of users in the
public input. It writes separate slices even if some public keys coincide.
The generated instruction skeleton never branches on key equality. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8400
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8000
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u : ℕ} (keys : Fin u → Pub p)

abbrev slots (p : Profile) (u : ℕ) := u * width p

def owner (p : Profile) (j : Fin (slots p u)) : Fin u :=
  ((finProdFinEquiv (m:=u) (n:=width p)).symm j).1

def slice (p : Profile) (i : Fin u) : List (Fin (slots p u)) :=
  (List.finRange (width p)).map fun j => finProdFinEquiv (i,j)

theorem slice_mem (i : Fin u) (j : Fin (slots p u)) :
    j ∈ slice p i ↔ owner p j = i := by
  rw [slice,List.mem_map]
  constructor
  · rintro ⟨l,_,rfl⟩
    simp [owner]
  · intro h
    subst i
    exact ⟨((finProdFinEquiv (m:=u) (n:=width p)).symm j).2,by simp,
      (finProdFinEquiv (m:=u) (n:=width p)).apply_symm_apply j⟩

theorem distinct_slice (p : Profile) (i : Fin u) : (slice p i).Nodup := by
  apply (List.nodup_finRange _).map
  intro a b h
  exact (Prod.mk.inj (finProdFinEquiv.injective h)).2

def indices (p : Profile) (s : Finset (Fin u)) : Finset (Fin (slots p u)) :=
  Finset.univ.filter fun j => owner p j ∈ s

def chunk (w : ℕ) (i : Fin u) :=
  Fetch.batchAt (pick keys) w (row keys i) (slice p i)

def code (w : ℕ) := (List.finRange u).flatMap (chunk keys w)
def tape (w : ℕ) := StructPort.stream (w:=slots p u+w) (code keys w)

open Fetch Physical.Suffix
variable (h : Tape p) (T : Table p) (w : ℕ)

/-- Freshness is a property of the user index, not the oracle address. -/
theorem chunk_ok (s : Finset (Fin u)) (i : Fin u) (fresh : i ∉ s) :
    Pull h T (chunk keys w i)
      (view p _ w (staged (pick keys) h T (indices p s),initial p (w+1)))
      (view p _ w (staged (pick keys) h T (indices p (Insert.insert i s)),initial p (w+1))) := by
  let c := Fin.natAdd (slots p u) (0 : Fin (w+1))
  let r := row keys i
  have clean (a : Finset (Fin (slots p u))) : held (pick keys) h T w a c = false := by
    unfold held c
    rw [high]
  have start := ask_move (h:=h) (T:=T) (request r) (initial p 0).1 c _ (clean (indices p s))
  rw [Equiv.swap_apply_left] at start
  have mid := samples_ok (pick keys) h T w r (indices p s) _ (distinct_slice p i)
    (by
      intro j hj
      have e := (slice_mem i j).mp hj
      change row keys (owner p j) = row keys i
      rw [e])
    (by intro j hj; simp [indices,(slice_mem i j).mp hj,fresh])
  have eq : (slice p i).toFinset ∪ indices p s = indices p (Insert.insert i s) := by
    ext j
    simp [indices,slice_mem]
  rw [eq] at mid
  have stop := ask_move (h:=h) (T:=T) (request r) (request r) c _
    (clean (indices p (Insert.insert i s)))
  rw [Equiv.swap_apply_right] at stop
  exact (((start.next (read_row h T r _)).next mid).next (erase_row h T r _)).next stop

theorem scan (xs : List (Fin u)) (nd : xs.Nodup) :
    Pull h T (xs.reverse.flatMap (chunk keys w)) (initial p (slots p u+(w+1)))
      (view p _ w (staged (pick keys) h T (indices p xs.toFinset),initial p (w+1))) := by
  induction xs with
  | nil =>
    have eq : view p _ w (staged (pick keys) h T (indices p ([].toFinset : Finset (Fin u))),
        initial p (w+1)) = initial p (slots p u+(w+1)) := by
      refine Prod.ext rfl ?_
      change concat (staged (pick keys) h T (indices p ([].toFinset : Finset (Fin u))),
        (fun _ : Fin (w+1) => false)) = _
      funext j
      refine Fin.addCases ?_ ?_ j
      · intro l; rw [low]; simp [staged,indices,initial]
      · intro l; rw [high]; rfl
    rw [eq]; intro ψ; rfl
  | cons i xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.toFinset_cons]
    exact (ih nd.2).next (chunk_ok keys h T w xs.toFinset i (by simpa using nd.1))

theorem loaded : Pull h T (code keys w) (initial p (slots p u+(w+1)))
    (view p _ w (bank keys h T,initial p (w+1))) := by
  have ok := scan keys h T w _ (List.nodup_reverse.mpr (List.nodup_finRange u))
  have same : staged (pick keys) h T (indices p (List.finRange u).reverse.toFinset) =
      bank keys h T := by
    funext i
    simp [staged,indices,bank]
  rw [same,List.reverse_reverse] at ok
  exact ok

theorem parsed :
    let s := parse (slots p u+w) (tape keys w)
    prepared (gate h T s.boot) s.initial =
      Loader.vector (view p _ w (bank keys h T,initial p (w+1))) ∧
    ∀ i, read (bank keys h T) i = h (.inl (keys i)) := by
  dsimp only [tape,StructPort.stream]
  rw [Assembler.parse_emit]
  exact ⟨(loaded keys h T w).start,read_bank keys h T⟩

theorem equivalent :
    let s := parse (slots p u+w) (tape keys w)
    let d := parse (slots p u+w) (Demand.tokens (pick keys) w)
    prepared (gate h T s.boot) s.initial = prepared (gate h T d.boot) d.initial :=
  (parsed keys h T w).1.trans (Digest.parsed keys w h T).1.symm

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
