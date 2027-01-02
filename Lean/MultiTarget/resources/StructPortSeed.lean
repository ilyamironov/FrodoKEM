import StructPortBank

/-! Fixed-port G₂ payload. The prekey comes from the live private hash.
Presence and enable jointly guard the hash, including on the empty
intermediate component of a decompressed state. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Cell.Bank
open QuantumPuncture QuantumSparseHadamard
open QROM (wordXor wordXor_cancel)
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 470000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {R : Type} {b : ℕ} {p : Profile} (h : Tape p) (T : Table p)

def mark (p : Profile) (b : ℕ) : List (Op p (Width b)) :=
  [.localGate (.ccx (ix b (ctl 2)) (ix b (ctl 1)) (ix b (ctl 3)))]

def prekey (p : Profile) (b : ℕ) :=
  mark p b ++ askHash p (ix b (ctl 3)) ++ mark p b

def addKey (r : Header p) (v : Field p) : Header p :=
  (r.1,r.2.1,wordXor r.2.2 (privateCode p v))

theorem prekey_ok (r : Header p) (en : Bool) (y : Bits b) (o : Option (Word b)) :
    Pull h T (prekey p b) (place r en y o)
      (place (if en && o.isSome then addKey r (h r.2.1) else r) en y o) := by
  let u := bits en y o ∘ (ix b).symm
  let j := ix b (ctl 3)
  let z := Physical.HeaderGate.put u j (en && o.isSome)
  have one (t : Header p) (v : Bits (Width b)) :
      Pull h T (mark p b) (t,v) (t,Physical.HeaderGate.put v j (v (ix b (ctl 2)) && v (ix b (ctl 1)))) :=
    Physical.HeaderGate.Runs.pull (Physical.HeaderGate.ccx t v
      (by simp [ctl]) (by simp [ctl]) (by simp [ctl]))
  have first : Pull h T (mark p b) (r,u) (r,z) := by
    simpa [z,u,ctl,bits,j] using one r u
  have last (t : Header p) : Pull h T (mark p b) (t,z) (t,u) := by
    have m := one t z
    have e (k : Fin 4) (ne : k ≠ 3) : z (ix b (ctl k)) = u (ix b (ctl k)) :=
      Physical.HeaderGate.other _ _ (by simp [j,ctl,ne])
    rw [e 2 (by decide),e 1 (by decide)] at m
    simpa [z,u,ctl,bits,j] using m
  have mid := hash_ok h T j r.2.1 r.1 r.2.2 z
  have zj : z j = (en && o.isSome) := by simp [z,j,u,ctl,bits]
  rw [zj] at mid
  have done := (first.next mid).next (last _)
  unfold prekey
  split <;> rename_i cond
  · rw [ite_eq_left cond] at done; exact done
  · rw [ite_eq_right cond] at done; exact done

abbrev Front (p : Profile) (b : ℕ) := Header p × Bool × Bits b

def plus (e : R ≃ Word b) (v : R × Field p) (z : Front p b) : Front p b :=
  if z.2.1 then (addKey z.1 v.2,true,wordXor z.2.2 (digits (e v.1))) else z

theorem plus_twice (e : R ≃ Word b) (v : R × Field p) (z : Front p b) :
    plus e v (plus e v z) = z := by
  rcases z with ⟨r,en,y⟩
  cases en <;> simp [plus,addKey]

def paired (p : Profile) (e : R ≃ Word b) :
    Port (Figure5QuantumCPA.Addr p) (R × Field p) (Front p b) where
  address z := z.1.2.1
  write v := ⟨plus e v,plus e v,plus_twice e v,plus_twice e v⟩
  fixed _ z := by change (plus _ _ z).1.2.1 = _; unfold plus; split <;> rfl

def front (z : Front p b) := place z.1 z.2.1 z.2.2

def updateOps (p : Profile) (b : ℕ) := controlledXor (output b) p ++ prekey p b

theorem update_ok (e : R ≃ Word b) :
    Writes (seedPort h (paired p e)) e h T (updateOps p b) front := by
  intro z o
  let P := seedPort h (paired p e)
  let U := QuantumDecapInstrument.Sequence.update P (o.map e.symm)
  obtain ⟨x,rfl⟩ := U.surjective z
  change Pull h T _ (front (U.symm (U x)) _) (front (U x) _)
  rw [Equiv.symm_apply_apply]
  rcases x with ⟨r,en,y⟩
  have done := (copy (h:=h) (T:=T) r en y o).next (prekey_ok h T r en _ o)
  cases o with
  | none =>
    change Pull h T _ (place r en y none) (place r en y none)
    have z : wordXor y (fun _ => false) = y := by funext i; simp [wordXor]
    cases en <;> simpa [z,updateOps] using done
  | some i =>
    change Pull h T _ (place r en y (some i))
      (front (plus e (e.symm i,h r.2.1) (r,en,y)) (some i))
    cases en <;> simpa [plus,front,updateOps] using done

def program (p : Profile) (b : ℕ) := lookup (cell b) (updateOps p b)

theorem program_ok (e : R ≃ Word b) (s : State (Register p (Width b)))
    (z : Front p b) (i : Option (Word b)) :
    gate h T (block (program p b)) s (front z i) =
      SparseDB.payload (seedPort h (paired p e)) e (fun y j => s (front y j)) z i :=
  lookup_ok _ _ (fun z => layout z.1 z.2.1 z.2.2) (update_ok h T e) s z i

theorem program_length (p : Profile) (b : ℕ) :
    (program p b).length ≤ 69*b + BitLinear.gates (p.secBytes*8) + 6 := by
  have bound := lookup_length (cell b) (updateOps p b)
  simp only [updateOps,List.length_append,xor_length,prekey,mark,List.length_cons,List.length_nil,
    hash_length] at bound
  unfold program updateOps prekey mark
  omega

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Cell.Bank
