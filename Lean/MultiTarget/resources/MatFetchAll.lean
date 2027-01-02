import MatFetchPort
import PhysSuffix

/-! Load the complete address space through one header of each kind.
The parser sees ordinary instructions with explicit header comparisons. -/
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
open Physical.Suffix
open scoped InnerProductSpace

theorem Pull.start {g : List (Op p w)} {x y : Register p w}
    (ok : Pull h T g x y) :
    prepared (Assembly.gate h T (block g)) x = Loader.vector y := by
  let U := Assembly.gate h T (block g)
  have eq (v : State (Register p w)) :
      inner ℂ (U (Loader.vector x)) v = inner ℂ (Loader.vector y) v := by
    obtain ⟨z,rfl⟩ := U.surjective v
    rw [U.inner_map_map]
    simp only [Loader.vector, EuclideanSpace.inner_single_left,map_one,one_mul]
    exact (ok z).symm
  exact ext_inner_right ℂ eq

def view (p : Profile) (a w : ℕ) :
    Bits a × Register p (w+1) ≃ Register p (a+(w+1)) where
  toFun x := (x.2.1,concat (x.1,x.2.2))
  invFun x := ((concat.symm x.2).1,x.1,(concat.symm x.2).2)
  left_inv x := by simp
  right_inv x := by simp

section
variable (e : Fin a → Location p)
def staged (h : Tape p) (T : Table p) (s : Finset (Fin a)) : Bits a :=
  fun i => if i ∈ s then bit h T (e i) else false

/-- No oracle or header updates occur between the two queries. -/
def sampleBit (w : ℕ) (i : Fin a) : List (Op p (a+(w+1))) :=
  capture (Fin.castAdd (w+1) i) (lane (e i))

def samples (w : ℕ) (xs : List (Fin a)) :=
  xs.reverse.flatMap (sampleBit e w)

def batchAt (w : ℕ) (r : RowID p) (toBits : List (Fin a)) : List (Op p (a+(w+1))) :=
  let c := Fin.natAdd a (0 : Fin (w+1))
  let q := query (a+(w+1)) r
  ask (request r) c ++ [q] ++ samples e w toBits ++
    [q] ++ ask (request r) c

def held (h : Tape p) (T : Table p) (w : ℕ) (s : Finset (Fin a)) :=
  concat (staged e h T s,fun _ : Fin (w+1) => false)

theorem sampleBit_ok (h : Tape p) (T : Table p) (w : ℕ) (s : Finset (Fin a))
    (i : Fin a) (hi : i ∉ s) (r : RowID p) (hr : rowOf (e i) = r) :
    Pull h T (sampleBit e w i) (reply h T r,held e h T w s)
      (reply h T r,held e h T w (insert i s)) := by
  let v := staged e h T s
  let u : Bits (w+1) := fun _ => false
  let j := Fin.castAdd (w+1) i
  have eq :
      (if bit h T (e i) then Local.flip j (concat (v,u)) else concat (v,u)) =
        concat (staged e h T (insert i s),u) := by
    have zero : v i = false := by simp [v,staged,hi]
    have upd : staged e h T (insert i s) = Function.update v i (bit h T (e i)) := by
      funext k
      by_cases hk : k = i <;> simp [hk,staged,v]
    rw [upd,← Physical.Suffix.replace]
    by_cases b : bit h T (e i) = true
    · simp [b,Local.flip,j,low,zero]
    · rw [ite_eq_right b, Bool.eq_false_iff.mpr b, ←zero,←low v u i,Function.update_eq_self]
  have ok := capture_ok (h:=h) (T:=T) j (lane (e i)) (reply h T r) (concat (v,u))
  rw [← hr,lane_reply,eq] at ok
  subst r
  exact ok

theorem samples_ok (h : Tape p) (T : Table p) (w : ℕ) (r : RowID p)
    (s : Finset (Fin a)) (xs : List (Fin a)) (nd : xs.Nodup)
    (hr : ∀ i ∈ xs, rowOf (e i) = r) (fresh : ∀ i ∈ xs, i ∉ s) :
    Pull h T (samples e w xs) (reply h T r,held e h T w s)
      (reply h T r,held e h T w (xs.toFinset ∪ s)) := by
  induction xs with
  | nil =>
    rw [List.toFinset_nil,Finset.empty_union]
    intro ψ; rfl
  | cons i xs ih =>
    rw [List.nodup_cons] at nd
    have step := ih nd.2 (fun j hj => hr j (List.mem_cons_of_mem i hj))
      (fun j hj => fresh j (List.mem_cons_of_mem i hj))
    have hi : i ∉ xs.toFinset ∪ s := by
      simp only [Finset.mem_union,List.mem_toFinset,nd.1,fresh i List.mem_cons_self,or_self,not_false_eq_true]
    rw [samples,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
        List.toFinset_cons,Finset.insert_union]
    exact step.next (sampleBit_ok e h T w _ i hi r (hr i List.mem_cons_self))

def selected (rs : Finset (RowID p)) :=
  Finset.univ.filter fun i => rowOf (e i) ∈ rs

variable (dst : RowID p → List (Fin a))
    (nodup : ∀ r, (dst r).Nodup)
    (mem : ∀ r i, i ∈ dst r ↔ rowOf (e i) = r)

include nodup mem in
theorem batchAt_ok (h : Tape p) (T : Table p) (w : ℕ) (rs : Finset (RowID p))
    (r : RowID p) (fresh : r ∉ rs) :
    Pull h T (batchAt e w r (dst r))
      (view p a w (staged e h T (selected e rs),initial p (w+1)))
      (view p a w (staged e h T (selected e (insert r rs)),initial p (w+1))) := by
  let c := Fin.natAdd a (0 : Fin (w+1))
  have clean (s : Finset (Fin a)) : held e h T w s c = false := by
    unfold held c
    rw [high]
  have start := ask_move (h:=h) (T:=T) (request r) (initial p 0).1 c _ (clean (selected e rs))
  rw [Equiv.swap_apply_left] at start
  have mid := samples_ok e h T w r (selected e rs) _ (nodup r)
    (by intro i hi; exact (mem r i).mp hi)
    (by
      intro i hi
      have eq := (mem r i).mp hi
      simp [selected,eq,fresh])
  have eq : (dst r).toFinset ∪ selected e rs = selected e (insert r rs) := by
    ext i
    simp [mem,selected]
  rw [eq] at mid
  have stop := ask_move (h:=h) (T:=T) (request r) (request r) c _
    (clean (selected e (insert r rs)))
  rw [Equiv.swap_apply_right] at stop
  exact (((start.next (read_row h T r _)).next mid).next (erase_row h T r _)).next stop

def gatherAt (w : ℕ) (xs : List (RowID p)) :=
  xs.reverse.flatMap (fun r => batchAt e w r (dst r))

include nodup mem in
theorem gatherAt_ok (h : Tape p) (T : Table p) (w : ℕ) (xs : List (RowID p)) (nd : xs.Nodup) :
    Pull h T (gatherAt e dst w xs) (initial p (a+(w+1)))
      (view p a w (staged e h T (selected e xs.toFinset),initial p (w+1))) := by
  induction xs with
  | nil =>
    have eq : view p a w (staged e h T (selected e [].toFinset),initial p (w+1)) =
        initial p (a+(w+1)) := by
      refine Prod.ext rfl ?_
      change concat (staged e h T (selected e [].toFinset),(fun _ : Fin (w+1) => false)) = _
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j; rw [low]; simp [staged,selected,initial]
      · intro j; rw [high]; rfl
    rw [eq]; intro ψ; rfl
  | cons r xs ih =>
    rw [List.nodup_cons] at nd
    rw [gatherAt,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.toFinset_cons]
    exact (ih nd.2).next (batchAt_ok e dst nodup mem h T w xs.toFinset r (by simpa using nd.1))

end

variable (e : Fin a ≃ Location p)
def batch (w : ℕ) (r : RowID p) := batchAt e w r (destinations e r).toList

def gather (w : ℕ) (xs : List (RowID p)) := xs.reverse.flatMap (batch e w)

theorem batch_ok (h : Tape p) (T : Table p) (w : ℕ) (rs : Finset (RowID p))
    (r : RowID p) (fresh : r ∉ rs) :
    Pull h T (batch e w r)
      (view p a w (staged e h T (selected e rs),initial p (w+1)))
      (view p a w (staged e h T (selected e (insert r rs)),initial p (w+1))) :=
  batchAt_ok e (fun r => (destinations e r).toList) (fun _ => Finset.nodup_toList _)
    (fun r i => Finset.mem_toList.trans (mem_destinations e r i)) h T w rs r fresh

theorem gather_ok (h : Tape p) (T : Table p) (w : ℕ) (xs : List (RowID p)) (nd : xs.Nodup) :
    Pull h T (gather e w xs) (initial p (a+(w+1)))
      (view p a w (staged e h T (selected e xs.toFinset),initial p (w+1))) :=
  gatherAt_ok e (fun r => (destinations e r).toList) (fun _ => Finset.nodup_toList _)
    (fun r i => Finset.mem_toList.trans (mem_destinations e r i)) h T w xs nd

def saved (h : Tape p) (T : Table p) : Bits a := bit h T ∘ e

def boot (w : ℕ) := gather e w Finset.univ.toList

theorem boot_ok (h : Tape p) (T : Table p) (w : ℕ) :
    prepared (Assembly.gate h T (block (boot e w))) (initial p (a+(w+1))) =
      Loader.vector (view p a w (saved e h T,initial p (w+1))) := by
  have out := (gather_ok e h T w _ Finset.univ.nodup_toList).start
  have same : staged e h T (selected e Finset.univ) = saved e h T := by
    funext i; simp [saved,staged,selected]
  rwa [Finset.toList_toFinset,same] at out

theorem parsed (h : Tape p) (T : Table p) (w : ℕ) (tail : List (Op p (a+(w+1))))
    (ps : List (Segment p (a+(w+1)))) (signal : Fin (a+(w+1))) :
    let z := parse (a+w) (Assembler.emit ⟨boot e w,ps,tail,signal⟩)
    prepared (Assembly.gate h T z.boot) z.initial =
      Loader.vector (view p a w (saved e h T,initial p (w+1))) := by
  rw [Assembler.parse_emit]; exact boot_ok e h T w

def memory (d : Bits a) : Loader.Mem p :=
  (Loader.bank (fun x j => d (e.symm (.inl (x,j)))),
   Loader.bank (fun x j => d (e.symm (.inr (x,j)))))

@[simp] theorem memory_saved (h : Tape p) (T : Table p) :
    memory e (saved e h T) = Loader.loaded h T := by
  simp only [memory,saved,Function.comp_apply,Equiv.apply_symm_apply]
  rfl

end Fetch
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
