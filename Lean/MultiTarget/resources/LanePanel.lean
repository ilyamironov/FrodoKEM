import RoutePackedPanel
import BitRecordSelect

/-! A reversible interface between the binary port and the sparse route.
Only the fixed-profile source frame and the external control are used by
the conversion. Neither the history nor any database row is enumerated. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Panel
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
variable {p : Profile} {w : ℕ}
open MatrixOracle.Fetch Source.Translate
open Figure5LimitedEncoding (bits)
open Physical.Suffix NormalForm.BitCircuit
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "cx" => BitRecord.Select.direct p

abbrev raw (p : Profile) := portWidth p + spill p
abbrev sig (p : Profile) := BitSparse.Packed.signals p (addressWidth p)
abbrev size (p : Profile) := raw p + (1 + sig p)
abbrev width (p : Profile) := BitSparse.Packed.localSize (size p)

def data (e : Bool) (f : Source.Frame p) : Register p (size p) :=
  ((initial p 0).1,concat (concat (portCode p (divide p f).1,(divide p f).2),
    concat (fun _ => e,fun _ => false)))

def stage (e : Bool) (f : Source.Frame p) : Register p (size p) :=
  let y := BitSparse.Packed.staged f
  ((y.2.1,f.2.1,y.2.2.1),concat (fun _ => false,concat (fun _ => e,
    concat (privateAddr p f.2.1,concat (NormalForm.BitCircuit.wires ((cx).encode y.1),Route.pad y.2.2.2.1 y.2.2.2.2)))))

def input (e : Bool) (f : Source.Frame p) : Register p (width p) :=
  BitSparse.Packed.pad (data e f) false

def output (e : Bool) (f : Source.Frame p) : Register p (width p) :=
  BitSparse.Packed.pad (stage e f) false

abbrev Item (p : Profile) := Bool × Source.Frame p

def start (x : Item p) := data x.1 x.2
def ready (x : Item p) := stage x.1 x.2

theorem start_inj (p : Profile) : Function.Injective (start (p:=p)) := by
  rintro ⟨e,x⟩ ⟨f,y⟩ h
  simp only [start,data,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  exact Prod.ext (congrFun h.2.2.1 0)
    ((divide p).injective (Prod.ext ((portCode p).injective h.2.1.1) h.2.1.2))

theorem ready_inj (p : Profile) : Function.Injective (ready (p:=p)) := by
  rintro ⟨e,x⟩ ⟨f,y⟩ h
  simp only [ready,stage,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  refine Prod.ext (congrFun h.2.2.1 0) (Prod.ext h.1.1 (Prod.ext h.1.2.1 ?_))
  refine Measured.parts (funext fun j => ?_) h.1.2.2
  have v := congrFun h.2.2.2.2.2 (Route.addr (spill p) (.inr (.inl j)))
  simp only [Route.pad,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] at v
  exact v

theorem apart (x y : Item p) : start x ≠ ready y := by
  intro h
  simp only [start,ready,data,stage,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  have bad := congrFun h.2.2.2 (Fin.natAdd (bits p) (Fin.natAdd (addressWidth p)
    (Route.addr (spill p) (.inr (.inr 0)))))
  simp only [high,Route.pad,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] at bad
  contradiction

def prepare (p : Profile) : List (Op p (width p)) :=
  BitSparse.Packed.exchange start ready Finset.univ.toList

theorem prepare_ok (h : Tape p) (T : Table p) (e : Bool) (f : Source.Frame p) :
    Pull h T (prepare p) (input e f) (output e f) :=
  BitSparse.Packed.exchanged h T _ _ (start_inj p) (ready_inj p) apart _
    (Finset.nodup_toList _) (e,f) (by simp)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.Lane.Panel
