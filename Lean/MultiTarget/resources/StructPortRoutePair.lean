import StructPortRouteFrame

/-! Physical layout of the exposed cell, including the scratch
for decoding and the separate XOR destination. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Route
open NormalForm.BitCircuit QuantumSparseStorage.SlotGates
open QuantumPuncture QuantumSparseHadamard
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open QROM (wordXor)
open Cell.Bank (addKey)
variable {X R : Type} {q a b : ℕ} {p : Profile} (h : Tape p) (T : Table p)

def mark (p : Profile) (q a b : ℕ) : List (Op p (width q a b (extra b))) :=
  [.localGate (.ccx (ext q a b 1) (bank q a b).flag (ext q a b 2))]

def prekey (p : Profile) (q a b : ℕ) :=
  mark p q a b ++ askHash p (ext q a b 2) ++ mark p q a b

theorem prekey_ok (r : Header p) (x : Bits a) (en : Bool) (y : Bits b) (t : TBits q a b)
    (o : Option (Word b)) :
    Pull h T (prekey p q a b) (frame r x en y t o)
      (frame (if en && o.isSome then addKey r (h r.2.1) else r) x en y t o) := by
  let u := (frame r x en y t o).2
  let j := ext q a b 2
  let z := Physical.HeaderGate.put u j (en && o.isSome)
  have one (s : Header p) (v : Bits (width q a b (extra b))) :
      Pull h T (mark p q a b) (s,v) (s,Physical.HeaderGate.put v j
        (v (ext q a b 1) && v (bank q a b).flag)) :=
    Physical.HeaderGate.Runs.pull (Physical.HeaderGate.ccx s v
      (by simp [ext,rest]) (by simp [ext,rest,bank,part]) (by simp [ext,rest,bank,part]))
  have control : u (ext q a b 1) = en := by simp [u,frame,line,at_ix,ext,rest,bit,pad]
  have flag : u (bank q a b).flag = o.isSome := by simp [u,frame,line,at_ix,bank,part,bit,payload]
  have first : Pull h T (mark p q a b) (r,u) (r,z) := by
    simpa only [control,flag] using one r u
  have last (s : Header p) : Pull h T (mark p q a b) (s,z) (s,u) := by
    have m := one s z
    have e (k) (ne : k ≠ j) : z k = u k := Physical.HeaderGate.other _ _ ne
    rw [e _ (by simp [j,ext,rest]),e _ (by simp [j,ext,rest,bank,part]),control,flag] at m
    simpa [z] using m
  have mid := hash_ok h T j r.2.1 r.1 r.2.2 z
  have zj : z j = (en && o.isSome) := by simp [z,j,u,frame,line,at_ix,ext,rest,bit,pad]
  rw [zj] at mid
  have done := (first.next mid).next (last _)
  unfold prekey
  split <;> rename_i cond
  · rw [ite_eq_left cond] at done; exact done
  · rw [ite_eq_right cond] at done; exact done

abbrev Visible (X : Type) (p : Profile) (b : ℕ) :=
  X × PortT p × Bits (p.secBytes*8) × Bool × Bits b

def plus (e : R ≃ Word b) (v : R × Field p) (z : Visible X p b) : Visible X p b :=
  if z.2.2.2.1 then (z.1,z.2.1,wordXor z.2.2.1 (privateCode p v.2),true,
    wordXor z.2.2.2.2 (Cell.digits (e v.1))) else z

theorem plus_twice (e : R ≃ Word b) (v : R × Field p) (z : Visible X p b) :
    plus e v (plus e v z) = z := by
  rcases z with ⟨x,r,k,en,y⟩
  cases en <;> simp [plus]

def paired (X : Type) (p : Profile) (e : R ≃ Word b) :
    Port X (R × Field p) (Visible X p b) where
  address z := z.1
  write v := ⟨plus e v,plus e v,plus_twice e v,plus_twice e v⟩
  fixed _ z := by change (plus _ _ z).1 = _; unfold plus; split <;> rfl

def updateOps (p : Profile) (q a b : ℕ) := Cell.controlledXor (output q a b) p ++ prekey p q a b

variable (tag : X → Figure5QuantumCPA.Addr p) (keyBits : X → Bits a) (tabBits : X → TBits q a b)
def head (z : Visible X p b) : Header p := (z.2.1,tag z.1,z.2.2.1)
def showCell (z : Visible X p b) :=
  frame (head tag z) (keyBits z.1) z.2.2.2.1 z.2.2.2.2 (tabBits z.1)

theorem update_ok (e : R ≃ Word b) :
    Cell.Writes (seedPort (h ∘ tag) (paired X p e)) e h T (updateOps p q a b)
      (showCell tag keyBits tabBits) := by
  intro z o
  let P := seedPort (h ∘ tag) (paired X p e)
  let U := QuantumDecapInstrument.Sequence.update P (o.map e.symm)
  obtain ⟨x,rfl⟩ := U.surjective z
  change Pull h T _ (showCell _ _ _ (U.symm (U x)) _) (showCell _ _ _ (U x) _)
  rw [Equiv.symm_apply_apply]
  rcases x with ⟨x,r,k,en,y⟩
  let R : Header p := (r,tag x,k)
  have done := (copy (h:=h) (T:=T) R (keyBits x) en y (tabBits x) o).next
    (prekey_ok h T R (keyBits x) en _ (tabBits x) o)
  cases o with
  | none =>
    change Pull h T _ (frame R (keyBits x) en y (tabBits x) none) (frame R (keyBits x) en y (tabBits x) none)
    have z : wordXor y (fun _ => false) = y := by funext i; simp [wordXor]
    cases en <;> simpa [z,updateOps] using done
  | some i =>
    change Pull h T _ (frame R (keyBits x) en y (tabBits x) (some i))
      (showCell tag keyBits tabBits (plus e (e.symm i,h (tag x)) (x,r,k,en,y)) (some i))
    cases en <;> simpa [plus,showCell,head,addKey,R,updateOps] using done

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Route
