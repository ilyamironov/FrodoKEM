import QCompare

/-! # Coherent encryption check using the shared expansion port

The response is decoded by selecting the right summand and grouping
eight consecutive low-bit-first bits at a time. This is a fixed routing.
The arithmetic circuit uses neither an input enumeration nor a table
of precomputed encryption results. -/
namespace Frodo.Security.SeedOnly.UniformGate.Arithmetic
open Frodo Figure5Profile Figure5Expansion
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
set_option warn.classDefReducibility false
variable {p : Profile}
open QuantumPuncture RowCheck
open private Figure5Wire.read_len from SecurityProofs.Figure5.Wire
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

def unpackBytes (n : ℕ) (xs : Bits (8*n)) : Ietf.Bytes n :=
  ⟨(Figure5Wire.rawOctets (List.ofFn xs)).toArray, by
    simp only [List.size_toArray,Figure5Wire.rawOctets,Figure5Wire.read_len,List.length_ofFn]
    omega⟩

theorem unpack_bytes (n : ℕ) (xs : Ietf.Bytes n) :
    unpackBytes n (bytes n xs) = xs := by
  have h : List.ofFn (bytes n xs) = Figure5Wire.field xs := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_ofFn]
    rfl
  apply Vector.toArray_inj.mp
  simp [unpackBytes,h,Figure5Wire.field,Ietf.octets]

open AdaptiveNoise
def response (p : Profile) (x : Bits (rowBits p)) : Row p .enc :=
  let r := (@concat 1 (8*(2*Fintype.card (slots p.n .key)) +
    8*(2*Fintype.card (slots p.n .enc)))).symm x
  unpackBytes _ ((@concat (8*(2*Fintype.card (slots p.n .key)))
    (8*(2*Fintype.card (slots p.n .enc)))).symm r.2).2

theorem response_eq (x : Row p .enc) :
    response p (publicCode p (.inr x)) = x := by
  change unpackBytes _ ((@concat (8*(2*Fintype.card (slots p.n .key)))
    (8*(2*Fintype.card (slots p.n .enc)))).symm
      ((@concat 1 _).symm (concat (fun _ => true,concat (fun _ => false,bytes _ x)))).2).2 = x
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,unpack_bytes]

variable (base : Ietf.Primitives)
def flag (h : Head p) :=
  compareRow base h.2.2.1 h.2.2.2.1 (response p h.2.1) h.2.2.2.2 false

def checkGate (p : Profile) :=
  Local.toggleGate (H := Head p) (w := 1) 0 (fun x => flag base x.1) (by intros; rfl)

theorem apply_gate (ψ : State (Reg p)) (h : Head p) (b : Bool) :
    checkGate base p ψ (h,wire b) = ψ (h,wire (b ^^ flag base h)) := by
  change ψ (Local.toggle 0 (fun x : Reg p => flag base x.1) (h,wire b)) = _
  cases e : flag base h
  · simp [Local.toggle,e]
  · simp only [Local.toggle,e,ite_true]
    apply congrArg (fun y => ψ (h,y))
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp [Local.flip,RowCheck.wire]

def oracle (p : Profile) : Shared.Circuit p (Reg p) :=
  .seq (.seq (lookup p) (.fixed (checkGate base p))) (lookup p)

theorem calls (p : Profile) : (oracle base p).queries = 2 := by
  simp [Shared.Circuit.queries,oracle,Shared.Circuit.charge,lookup]

variable (T : Table p) (ψ : State (Reg p))

theorem oracle_apply (pk : Pub p) (m : Field p) (s : Seed p) (ct : Body p) (b : Bool) :
    (oracle base p).run T ψ (blank pk m s ct b) =
      ψ (blank pk m s ct (b ^^ decide (ct = (pke p (primitives p base T)).encrypt pk m s))) := by
  rw [oracle,Shared.Circuit.run,Shared.Circuit.run,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,lookup_blank,Shared.Circuit.run,apply_gate,lookup_filled]
  have h : flag base (filled T pk m s ct) =
      decide (ct = (pke p (primitives p base T)).encrypt pk m s) := by
    change compareRow base pk m (response p (publicCode p (.inr (T .enc s)))) ct false = _
    rw [response_eq,compareRow_eq,Bool.false_xor]
  rw [h]

theorem no_leak (a : Shared.Address p) (y : Bits (rowBits p)) (z : Data p) (b : Bool)
    (absent : ∀ c, ψ ((a,y,z),wire c) = 0) :
    (oracle base p).run T ψ ((a,y,z),wire b) = 0 := by
  rw [oracle,Shared.Circuit.run,Shared.Circuit.run,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply,lookup_action,Shared.Circuit.run,apply_gate,
    lookup_action,QROM.wordXor_cancel,absent]

end
end Frodo.Security.SeedOnly.UniformGate.Arithmetic
