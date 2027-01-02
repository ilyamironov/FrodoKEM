import RouteReadBits
import PackedShadowTags
import WidePortShadow
namespace Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w k t : ℕ} (coin : Coins p t)
local notation "H" => PrivateCoins.eval coin

open Figure5LimitedEncoding (bits)
open Physical.Suffix

def tag (final : Bool) (x : Figure5QuantumCPA.Addr p) : Bool :=
  if final then !(Shadow.flags x).2 else (Shadow.flags x).1 && (Shadow.flags x).2

def enable (p : Profile) (final : Bool) (x : Bits (bits p)) :=
  if final then x (Shadow.lastPos p) else x (Shadow.pkPos p) && !x (Shadow.lastPos p)

theorem enable_tag (final : Bool) (x : Figure5QuantumCPA.Addr p) :
    enable p final (privateAddr p x) = tag final x := by
  let r : Register p 0 := (((initial p 0).1.1,x,fun _ => false),fun _ => false)
  have h := Shadow.tags (u:=0) r (fun _ => false)
  change (binary p 0 r (Shadow.address p 0 (Shadow.pkPos p)) ||
    binary p 0 r (Shadow.address p 0 (Shadow.lastPos p)),
    binary p 0 r (Shadow.address p 0 (Shadow.lastPos p)) == false) = Shadow.flags x at h
  rw [Shadow.address_ok,Shadow.address_ok] at h
  change (privateAddr p x _ || privateAddr p x _,privateAddr p x _ == false) = _ at h
  rw [enable,tag,← h]
  cases final <;> cases privateAddr p x (Shadow.pkPos p) <;>
    cases privateAddr p x (Shadow.lastPos p) <;> rfl

def gated (final : Bool) (x : Bits (bits p)) : Bits (p.secBytes*8) :=
  fun i => enable p final x && WidePort.answer coin x i

def conditional (h : Tape p) (final : Bool) (x : Register p w) :=
  if tag final x.1.2.1 then WidePort.hashOut h x else x

theorem gated_at (final : Bool) (r : Register p k) (x : Register p w)
    (ψ : State (Register p (WidePort.size p w k))) :
    (WidePort.hashPins p w k).gate (gated coin final) p ψ (WidePort.encode r x) =
      ψ (WidePort.encode r (conditional H final x)) := by
  let bus := WidePort.hashPins p w k
  have eq : bus.update (gated coin final) (WidePort.encode r x).2 =
      (WidePort.encode r (conditional H final x)).2 := by
    apply bus.update_eq
    · rw [show (WidePort.encode r x).2 ∘ bus.addr = privateAddr p x.1.2.1 from
        funext (WidePort.hash_address r x)]
      intro i
      rw [gated,enable_tag,WidePort.answer_ok,WidePort.hash_reply,WidePort.hash_reply]
      cases he : tag final x.1.2.1 <;> simp [conditional,he,WidePort.hashOut,QROM.wordXor]
    · intro i hi
      unfold conditional
      split
      · exact WidePort.hash_away r x H i hi
      · rfl
  exact congrArg (fun y => ψ (r.1,y)) eq

def delta (v : Field p) := Figure5QuantumCPA.pad (Figure5QuantumCPA.width p) (Figure5Wire.field v)

theorem split_bit (v : QROM.Word (Figure5QuantumCPA.width p)) (y : Field p) :
    Source.Translate.split p (QROM.wordXor v (delta y)) =
      (QROM.wordXor (Source.Translate.split p v).1 (privateCode p y),(Source.Translate.split p v).2) := by
  let r := Source.Translate.spill p
  let n := p.secBytes*8
  have sz : Figure5QuantumCPA.width p = n+r := by
    unfold n r Figure5QuantumCPA.width Source.Translate.spill
    ring
  let cast (x : Bits (Figure5QuantumCPA.width p)) : Bits (n+r) :=
    (Equiv.cast (congrArg Bits sz)) x
  have cast_at (x : Bits (Figure5QuantumCPA.width p)) (i : Fin (n+r)) :
      cast x i = x (Fin.cast sz.symm i) := by
    have gen {a b : ℕ} (h : a = b) (f : Bits a) (j : Fin b) :
        Equiv.cast (congrArg Bits h) f j = f (Fin.cast h.symm j) := by subst b; rfl
    exact gen sz x i
  let a := Source.Translate.split p v
  have both : concat a = cast v := (concat.apply_symm_apply _)
  change (@concat n r).symm (cast (QROM.wordXor v (delta y))) = (QROM.wordXor a.1 _,a.2)
  apply concat.injective
  rw [Equiv.apply_symm_apply]
  funext j
  have eq : cast (QROM.wordXor v (delta y)) j =
      (concat a j ^^ (Figure5Wire.field y)[j.val]?.getD false) := by
    rw [both,cast_at,cast_at]; rfl
  rw [eq]
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [low,low]
    exact congrArg (fun b => a.1 i ^^ b) (StructPort.Measured.private_bits y i).symm
  · intro i
    have past : (Figure5Wire.field y).length ≤ (Fin.natAdd n i).val := by
      rw [Figure5Wire.field_length]
      change 8*p.secBytes ≤ p.secBytes*8+i.val
      omega
    rw [high,high,List.getElem?_eq_none past]
    simp [a]

end
end Frodo.Security.SeedOnly.UniformGate.Coherent.Synth
