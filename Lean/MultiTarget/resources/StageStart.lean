import RouteInitialize

/-! The loader uses a fixed wire for each fetched bit and one fixed
swap-control wire. Its serialized block can be printed literally at
every width, independently of the rest of the circuit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Stage
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell RewindAmplify Simulation PrivateCoins Assembly MatrixOracle
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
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

open Assembler
variable {a m b : ℕ}

variable (e : Fin a ≃ Fetch.Location p)

theorem sample_ins (i : Fin a) (w b : ℕ) :
    ins (w:=a+w) (Fetch.sampleBit e w i) = ins (w:=a+b) (Fetch.sampleBit e b i) := by
  rfl

theorem samples_ins (xs : List (Fin a)) (w b : ℕ) :
    ins (w:=a+w) (Fetch.samples e w xs) = ins (w:=a+b) (Fetch.samples e b xs) := by
  unfold Fetch.samples Assembler.ins
  rw [List.flatMap_assoc,List.flatMap_assoc]
  exact congrArg (fun f => xs.reverse.flatMap f) (funext fun i => sample_ins e i w b)

theorem batch_ins (r : Fetch.RowID p) (w b : ℕ) :
    ins (w:=a+w) (Fetch.batch e w r) = ins (w:=a+b) (Fetch.batch e b r) := by
  have eq := samples_ins e (Fetch.destinations e r).toList w b
  cases r <;> simp only [Fetch.batch,Fetch.batchAt,Fetch.query,Fetch.ask,ins,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,instruction,issue,move,Fin.val_natAdd,Fin.val_zero] at eq ⊢ <;>
    rw [eq]

theorem boot_ins (w b : ℕ) :
    ins (w:=a+w) (Fetch.boot e w) = ins (w:=a+b) (Fetch.boot e b) := by
  unfold Fetch.boot Fetch.gather Assembler.ins
  rw [List.flatMap_assoc,List.flatMap_assoc]
  exact congrArg (fun f => (Finset.univ : Finset (Fetch.RowID p)).toList.reverse.flatMap f)
    (funext fun r => batch_ins e r w b)

theorem resize_ins (m b : ℕ) (hn : m+1 = a+b+1) :
    ins (Fetch.resize e (m+1) b hn) = ins (w:=a+0) (Fetch.boot e 0) := by
  obtain rfl := Nat.succ.inj hn
  exact boot_ins e b 0

theorem literal_start (p : Profile) (w : ℕ) :
    ins (Routed.Joint.launch p w) =
      ins (w:=MatrixOracle.slots p + 0) (Fetch.boot (MatrixOracle.index p) 0) := by
  unfold Routed.Joint.launch Fetch.beginOps
  exact resize_ins _ _ _ _

theorem start_eq (p : Profile) (w : ℕ) :
    Assembler.ins (Routed.Joint.launch p w) = Assembler.ins (Routed.Joint.launch p 0) :=
  (literal_start p w).trans (literal_start p 0).symm

end
end Frodo.Security.SeedOnly.UniformGate.Stage
