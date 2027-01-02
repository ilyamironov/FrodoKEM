import StructPortSeed

/-! Primitive and tape budgets for the routed seed/prekey payload. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Cell.Bank
open QuantumPuncture QuantumSparseHadamard Simulation
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {R : Type} {b n : ℕ} {p : Profile}

private theorem local_price (q : ℕ) (l : List (Local (Header p) n)) :
    ((gates l).map (Op.physical q)).sum ≤ l.length * localRate (portWidth p) := by
  induction l with
  | nil => simp [gates]
  | cons g l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (Local.price _ g).1 ih

private theorem xor_price (p : Profile) (b q : ℕ) :
    ((controlledXor (output b) p).map (Op.physical q)).sum = b := by
  simp [controlledXor,bitOps,List.map_map,Function.comp_def,Op.physical,Local.gates]

theorem program_price (p : Profile) (b q : ℕ) :
    blockPhysical q (program p b) ≤ 2*((34*b+1) * localRate (portWidth p)) + b + 2 +
      blockPhysical q (askHash p (ix b (ctl 3))) := by
  have bound := (local_price (p:=p) q (decompress (Header p) (cell b))).trans
    (Nat.mul_le_mul_right _ (decompress_length (cell b)))
  have one : ((mark p b).map (Op.physical q)).sum = 1 := rfl
  simp only [program,lookup,updateOps,prekey,blockPhysical,List.map_append,List.sum_append,
    xor_price,one]
  omega

variable (p : Profile) {width count : ℕ → ℕ}

theorem program_poly (hw : Poly width) (hq : Poly count) :
    Poly (fun i => blockPhysical (count i) (program p (width i))) := by
  let c (i : ℕ) : Fin (Width (width i)) := ix _ (ctl 3)
  have base := (Poly.const 2).mul ((((Poly.const 34).mul hw).add (Poly.const 1)).mul
    (Poly.const (localRate (portWidth p))))
  have key := (physical_poly (width:=fun i => width i+(width i+(width i+3))) p c hq).2
  exact (((base.add hw).add (Poly.const 2)).add key).of_le (fun i => program_price p _ _)

theorem width_poly (hw : Poly width) : Poly (fun i => Width (width i)) :=
  hw.add (hw.add (hw.add (Poly.const 4)))

theorem tokens_poly (hw : Poly width) :
    Poly (fun i => (stream (w:=width i+(width i+(width i+3))) (program p (width i))).length) := by
  have cols := hw.add (hw.add (hw.add (Poly.const 3)))
  have size := (((Poly.const 69).mul hw).add (Poly.const (BitLinear.gates (p.secBytes*8)))).add (Poly.const 6)
  refine ((((Poly.const 3).mul cols).add (Poly.const 6)).mul (size.add (Poly.const 1))).of_le ?_
  intro i
  exact (stream_length (w:=width i+(width i+(width i+3))) (program p (width i))).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (program_length _ _) _))

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Cell.Bank
