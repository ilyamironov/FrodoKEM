import WidePortTurn

namespace Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
open Frodo Figure5QuantumCPA Figure5Profile Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Assembly
open Frodo.KEM (Profile)
open Physical PrivateCoins StructPort QuantumSparseHadamard
open scoped Classical
noncomputable section
set_option maxRecDepth 9500
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w q k d H a b : ℕ}

open Physical.RoutedGate Control.Structural Simulation RewindAmplify
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Figure5LimitedEncoding (bits)
open MatrixOracle BitSparse BitSparse.Packed Physical.Suffix
open Source.Translate (divide spill split)

abbrev Reply (p : Profile) := Bits (f p) × Bits (s p)
abbrev Msg (p : Profile) := Measured.Msg p

/-- Repartition the same wires with the seed at the low end. -/
def rotate (p : Profile) : Msg p ≃ Reply p where
  toFun y := (y ∘ Measured.upper p,y ∘ Measured.lower p)
  invFun x i := if h : i.val < 8*p.seedSEBytes then x.2 ⟨i.val,h⟩ else
    x.1 ⟨i.val-8*p.seedSEBytes,by
      have hi := i.isLt
      unfold Figure5QuantumCPA.width at hi
      unfold f
      omega⟩
  left_inv y := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · apply congrArg y
      apply Fin.ext
      simp only [Measured.upper]; omega
  right_inv x := by
    apply Prod.ext <;> funext i
    · simp [Measured.upper]
    · change Fin (8*p.seedSEBytes) at i
      unfold Function.comp Measured.lower
      dsimp only
      rw [dite_eq_left i.isLt]
      rfl

abbrev Auxiliary (p : Profile) := Bits (key p) × Bits (s p) × Bits (s p) × Bits 3
abbrev Box (p : Profile) := Bits (addr p) × Reply p × Auxiliary p

def marker (e : Bool) (j : Fin 3) := if j=0 then true else if j=1 then e else false

def mask {n : ℕ} (x y : Bits n) := fun i => y i ^^ x i
@[simp] theorem erase {n : ℕ} (x y : Bits n) : mask x (mask x y) = y := by
  funext i; simp [mask]
@[simp] theorem load {n : ℕ} (x : Bits n) : mask x (fun _ => false) = x := by
  funext i; simp [mask]

/-- A permutation of the response wires and two XOR banks. -/
def route (p : Profile) : Box p ≃ Box p where
  toFun
    | (a,r,v,tmp,out,ctrl) =>
      let z := rotate p ((Source.Translate.split p).symm r)
      (a,(z.1,out),mask (material p a) v,tmp,z.2,mask (marker (active p a)) ctrl)
  invFun
    | (a,(hi,old),v,tmp,lo,ctrl) =>
      (a,Source.Translate.split p ((rotate p).symm (hi,lo)),mask (material p a) v,tmp,old,mask (marker (active p a)) ctrl)
  left_inv := by
    rintro ⟨a,r,v,t,o,c⟩
    simp
  right_inv := by
    rintro ⟨a,⟨hi,old⟩,v,t,lo,c⟩
    simp

theorem route_ok [LinearOrder (Derive p)] (cx : Address (Derive p) (key p))
    (hc : BitRecord.Select.Aligned cx) (y : Source.Wires p w) :
    route p (privateAddr p (y.1 0),Source.Translate.split p (y.2.1 0),fun _ => false,
      fun _ => false,fun _ => false,fun _ => false) =
      (privateAddr p (y.1 0),((Measured.stage y).2.2.1,fun _ => false),
        NormalForm.BitCircuit.wires (cx.encode (Measured.stage y).1),fun _ => false,
        (Measured.stage y).2.2.2.2,marker (Measured.stage y).2.2.2.1) := by
  simp only [route,Equiv.coe_fn_mk,load,Equiv.symm_apply_apply,material_ok cx hc,active_ok]
  rfl

theorem padding (en : Bool) (y : Bits b) :
    Route.pad en y = concat (fun _ => false,concat (y,marker en)) := by
  funext i
  obtain ⟨j|j|j,rfl⟩ := (Route.addr b).surjective i <;>
    simp [Route.pad,marker,Route.addr,low,high]

end
end Frodo.Security.SeedOnly.UniformGate.WidePort.Sparse.Turn
