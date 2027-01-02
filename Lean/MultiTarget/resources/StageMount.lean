import StageDevice

/-! A header read for each possible port value is followed by a clean
device and the same header reads. This leaves only the designated XOR
on the output. The proof permits spectators and a nonzero output bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout NormalForm.BitCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q d H n k u c : ℕ}

open Hardware StructPort.Route
variable {h : Tape p} {T : Table p} {I : Type} {f : Fn I Unit}
  (d : Device f) (a : Wiring I Unit d.Room n) (e : Header p ↪ I)

def capture (v : Header p ↪ Fin n) (l : List (Header p)) : List (Op p n) :=
  l.map (fun j => .localGate (.read j (v j)))

def lit (v : Header p ↪ Fin n) (x : Register p n) : Register p n :=
  (x.1,Local.flip (v x.1) x.2)

theorem capture_ok (v : Header p ↪ Fin n) (l : List (Header p)) (nd : l.Nodup)
    (x : Register p n) :
    Fetch.Pull h T (capture v l) x (if x.1 ∈ l then lit v x else x) := by
  rcases x with ⟨r,y⟩
  induction l generalizing y with
  | nil => simp [Fetch.Pull,capture]; intros; rfl
  | cons j l ih =>
    rw [List.nodup_cons] at nd
    have one : Fetch.Pull h T [.localGate (.read j (v j))] (r,y)
        (r,if r = j then Local.flip (v j) y else y) := by
      simpa [Fetch.reads] using
        (Fetch.reads_ok (h:=h) (T:=T) (v j) [j] (by simp) r y)
    have g := one.next (ih nd.2 _)
    by_cases eq : r = j
    · subst r
      simpa [nd.1,capture,lit] using g
    · simpa [eq,capture,lit] using g

def grab (v : Header p ↪ Fin n) := capture v Finset.univ.toList

theorem grab_ok (v : Header p ↪ Fin n) (x : Register p n) :
    Fetch.Pull h T (grab v) x (lit v x) := by
  simpa [grab] using capture_ok (h:=h) (T:=T) v _ Finset.univ.nodup_toList x

def flipOut (j : Fin n) (x : Register p n) (b : Bool) : Register p n :=
  (x.1,Function.update x.2 j (x.2 j ^^ b))

theorem add_single (v : Unit ↪ Fin n) (x : Register p n) (y : Unit → Bool) :
    Hardware.add v x y = flipOut (v ()) x (y ()) := by
  refine Prod.ext rfl ?_
  funext i
  by_cases e : i = v ()
  · subst i; simp [Hardware.add,here,flipOut]
  · exact (other v _ _ _ (by rintro ⟨⟩; exact Ne.symm e)).trans
      (Function.update_of_ne e _ _).symm

theorem lit_comm (v : Header p ↪ Fin n) (x : Register p n) (j : Fin n)
    (ne : ∀ t, v t ≠ j) (b : Bool) :
    lit v (flipOut j (lit v x) b) = flipOut j x b := by
  refine Prod.ext rfl ?_
  simp only [lit,flipOut,Local.flip,Function.update_of_ne (ne x.1).symm,
    Function.update_of_ne (ne x.1),Function.update_self,Bool.not_not]
  rw [Function.update_comm (ne x.1),Function.update_idem,Function.update_comm (ne x.1).symm,Function.update_eq_self]

def mounted : List (Op p n) :=
  grab (e.trans a.src) ++ (d.emit a (Header p)).map Op.localGate ++ grab (e.trans a.src)

theorem mounted_ok (x : Register p n) (clean : ∀ j, x.2 (a.tmp j) = false) :
    Fetch.Pull h T (mounted d a e) x
      (flipOut (a.dst ()) x (f ((lit (e.trans a.src) x).2 ∘ a.src) ())) := by
  let v := e.trans a.src
  let y := lit v x
  let b := f (y.2 ∘ a.src)
  have get : Fetch.Pull h T ((d.emit a (Header p)).map Op.localGate) y (flipOut (a.dst ()) y (b ())) := by
    rw [← add_single]
    intro s
    rw [Structural.Control.block_eq]
    refine d.ok a _ ?_ s
    intro j
    exact (Function.update_of_ne (a.away (e x.1) j).symm _ _).trans (clean j)
  have z := ((grab_ok v x).next get).next (grab_ok v _)
  dsimp only [y] at z
  rw [lit_comm v x _ (fun i => a.apart _ (e i))] at z
  exact z

theorem mounted_length :
    (mounted d a e).length ≤ Fintype.card (Header p) + d.gates + Fintype.card (Header p) := by
  simp only [mounted,grab,capture,List.length_append,List.length_map,Finset.length_toList,
    Finset.card_univ]
  exact Nat.add_le_add_right (Nat.add_le_add_left (d.length a _) _) _

theorem mounted_local (g : Op p n) (hg : g ∈ mounted d a e) :
    ∃ l, g = .localGate l := by
  simp only [mounted,grab,capture,List.mem_append,List.mem_map] at hg
  rcases hg with ((⟨j,_,rfl⟩ | ⟨j,_,rfl⟩) | ⟨j,_,rfl⟩) <;> exact ⟨_,rfl⟩

theorem mounted_physical (q : ℕ) :
    blockPhysical q (mounted d a e) ≤ (mounted d a e).length * localRate (portWidth p) + 1 := by
  have cost (xs : List (Op p n)) (ok : ∀ g ∈ xs, ∃ l, g = .localGate l) :
      (xs.map (Op.physical q)).sum ≤ xs.length * localRate (portWidth p) := by
    induction xs with
    | nil => simp
    | cons g xs ih =>
      obtain ⟨l,rfl⟩ := ok g (by simp)
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (by intros; apply ok; simp_all)) (Local.price _ l).1
  exact Nat.add_le_add_right (cost _ (mounted_local d a e)) _

end
end Frodo.Security.SeedOnly.UniformGate.Stage
