import SelectWriteWires

/-! Save the reply from the detector field to the history row selected by
the payload clock. The instruction tag and clock precede the source word. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 540000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open Structural.Control AddressWire.Install Free.Compact.SelectWrite
open BitRecord (span aux Format render zero)
variable {p : Profile} {n m b d : ℕ}

structure Place (n m b d : ℕ) where
  temp : ℕ
  dest : ℕ
  payload : ℕ
  rows : ℕ
  clear : temp + 2 ≤ payload
  after : payload + 20 + d ≤ dest
  reserve : dest + m ≤ rows
  room : rows + (d*b + aux b) ≤ n

namespace Place
variable (u : Place n m b d)

private def start (a : ℕ) {l : ℕ} (ok : a+l ≤ n) : Fin l → Fin n :=
  fun i => ⟨a+i.val,by omega⟩

def pins : Fin (span m b d) ↪ Fin n := by
  have a := u.after
  have c := u.reserve
  have z := u.room
  let f := start u.dest (n:=n) (l:=m) (by omega)
  let g := start u.rows u.room
  refine ⟨Fin.addCases f g,?_⟩
  intro i j
  revert j
  refine Fin.addCases ?_ ?_ i <;> intro i j <;> refine Fin.addCases ?_ ?_ j <;> intro j e <;>
    have h := congrArg Fin.val e <;>
    simp only [Fin.addCases_left,Fin.addCases_right,f,g,start] at h <;>
    apply Fin.ext <;> simp only [Fin.val_natAdd,Fin.val_castAdd] <;> omega

theorem sel_at (i : Fin m) : (u.pins (Fin.castAdd (d*b + aux b) i)).val = u.dest+i.val := by
  have a := u.after
  have c := u.reserve
  have z := u.room
  change (Fin.addCases (motive:=fun _ => Fin n)
    (start u.dest (n:=n) (l:=m) (by omega)) (start u.rows u.room) (Fin.castAdd (d*b + aux b) i)).val = _
  rw [Fin.addCases_left]
  rfl

theorem rows_at (i : Fin (d*b + aux b)) : (u.pins (Fin.natAdd m i)).val = u.rows+i.val := by
  have a := u.after
  have c := u.reserve
  have z := u.room
  change (Fin.addCases (motive:=fun _ => Fin n)
    (start u.dest (n:=n) (l:=m) (by omega)) (start u.rows u.room) (Fin.natAdd m i)).val = _
  rw [Fin.addCases_right]
  rfl

private theorem clear_at (x : Fin n) (e : x.val < u.dest ∨
    (u.dest+m ≤ x.val ∧ x.val < u.rows)) (i : Fin (span m b d)) : u.pins i ≠ x := by
  refine Fin.addCases ?_ ?_ i <;> intro j eq <;> have h := congrArg Fin.val eq
  · rw [sel_at] at h
    omega
  · rw [rows_at] at h
    have a := u.after
    have z := u.reserve
    omega

def board : Board n m b d := by
  have a := u.after
  have c := u.reserve
  have z := u.room
  have k := u.clear
  let t := start (u.payload+20) (n:=n) (l:=d) (by omega)
  let op : Fin n := ⟨u.payload+18,by omega⟩
  let t₀ : Fin n := ⟨u.temp,by omega⟩
  let t₁ : Fin n := ⟨u.temp+1,by omega⟩
  refine ⟨u.pins,t,op,t₀,t₁,?_⟩
  intro j
  have one : Function.Injective (extra u.pins (t j) t₀) :=
    extra_inj _ _ _ u.pins.injective
      (by simp only [t,t₀,start,Ne,Fin.ext_iff]; omega)
      (u.clear_at _ (by simp only [t,start];omega))
      (u.clear_at _ (by simp only [t₀];omega))
  refine extra_inj _ _ _ one (by simp only [op,t₁,Ne,Fin.ext_iff];omega) ?_ ?_
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro l
      change extra _ _ _ (atBit l) ≠ op
      rw [first]
      exact u.clear_at _ (by simp only [op];omega) _
    intro l
    simp only [extra,Fin.addCases_right]
    split <;> simp only [Ne,Fin.ext_iff,t,t₀,op,start] <;> omega
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro l
      change extra _ _ _ (atBit l) ≠ t₁
      rw [first]
      exact u.clear_at _ (by simp only [t₁];omega) _
    intro l
    simp only [extra,Fin.addCases_right]
    split <;> simp only [Ne,Fin.ext_iff,t,t₀,t₁,start] <;> omega

theorem data_eq (v : Bits n) (r : Header p) (x : Bits m) (rows : Fin d → Bits b)
    (sel : ∀ i : Fin m, ∀ j : Fin n, j.val = u.dest+i.val → v j = x i)
    (hist : ∀ i : Fin (d*b), ∀ j : Fin n, j.val = u.rows+i.val →
      v j = Physical.HistoryGate.rows rows i)
    (clean : ∀ j : Fin n, u.rows+d*b ≤ j.val → j.val < u.rows+d*b+aux b → v j = false) :
    u.board.data r v x rows = (r,v) := by
  unfold Board.data
  rw [BitRecord.unpack]
  refine UniformGate.Placement.put_eq _ _ _ _ rfl ?_ (fun _ _ => rfl)
  intro i
  change concat (x,concat (Physical.HistoryGate.rows rows,zero (aux b))) i = v (u.pins i)
  refine Fin.addCases (n:=d*b+aux b) ?_ ?_ i
  · intro j
    rw [Physical.Suffix.low]
    exact (sel j _ (u.sel_at j)).symm
  intro j
  rw [Physical.Suffix.high]
  refine Fin.addCases (n:=aux b) ?_ ?_ j
  · intro k
    rw [Physical.Suffix.low]
    exact (hist k _ (u.rows_at (Fin.castAdd _ k))).symm
  intro k
  rw [Physical.Suffix.high]
  have h : (u.pins (Fin.natAdd m (Fin.natAdd (d*b) k))).val =
      u.rows+(d*b+k.val) := u.rows_at _
  exact (clean _ (by omega) (by omega)).symm

end Place

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Save
