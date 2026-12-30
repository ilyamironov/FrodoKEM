import PhysSetup
import PhysLinear
import PhysPrinter
import SecurityProofs.Quantum.DecapXorReply

/-! A fixed three-instruction source that reads the seed table, submits
a ciphertext, and returns a single bit of the reply. -/
namespace Frodo.Security.SeedOnly.UniformGate.Witness
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Games Rewind Assembly
open QuantumChallengeCell QuantumDecapInstrument.Sequence
open Frodo.KEM (Profile)
open Source
open private Parallel.lane Parallel.lanes from SecurityProofs.Quantum.Figure5.MeasuredMultiParallel
open private QuantumMeasuredParallel.g1 QuantumMeasuredParallel.g2 QuantumMeasuredParallel.finalHash
  QuantumMeasuredParallel.port QuantumMeasuredParallel.perm QuantumMeasuredParallel.toggle
  from SecurityProofs.Quantum.MeasuredParallel
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9200
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 6800
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local notation "Z" => Source.Wires p 0
local notation "I" => Source.Wires p 0 × DB (Derive p) (Seed p)
local notation "J" => GHS5.Slot 1 1

def program (ct : Source.Cipher p) (j : Fin (replyWidth p)) : List (Opcode p) :=
  [.transform, .decap ct, .load j]

def family (ct : Source.Cipher p) (j : Fin (replyWidth p)) :=
  Physical.Printer.family p (fun _ => 1) 0 (program ct j)

def read (z : Z) := z.2.2.2 0

def finish (j : Fin (replyWidth p)) (k : Option (Field p)) :
    Wire.Machine p 1 1 Z :=
  let t : Wire.Machine p 1 1 Z := .done (Finset.univ.filter fun z => read z)
  if decapBits k j then .gate (localGate (.x 0)) t else t

def digestPort (p : Profile) : Port (Pub p) (Field p) (Source.Wires p 0) :=
  QuantumMeasuredParallel.g1 0

def seedQuery (p : Profile) : Port (Derive p) (Seed p × Field p) (Source.Wires p 0) :=
  QuantumMeasuredParallel.g2 0

def finalQuery (p : Profile) : Port (Final p) (Field p) (Source.Wires p 0) :=
  QuantumMeasuredParallel.finalHash 0

def main (ct : Source.Cipher p) (j : Fin (replyWidth p)) : Wire.Machine p 1 1 Z :=
  .pair (seedQuery p) (.final (finalQuery p) (.decap 0 ct.1 ct.2 (finish j)))

theorem lower (ct : Source.Cipher p) (j : Fin (replyWidth p)) (T : Table p) (g : G₁ p) :
    Wire.emit g (Parallel.compile (Source.run T (program ct j) (Source.start p 0 1))) Hist.empty =
      (.gate (lane p 0).prepare (.gate (fixedQuery (digestPort p) g) (main ct j))) := by
  have lane_eq : (lane p 0).active.toList = [(0 : Fin 1)] := by
    change ({0} : Finset (Fin 1)).toList = _
    simp
  simp only [program,Source.run,Source.start,Bool.false_eq_true,ite_false,Source.step,
    Parallel.compile,lane_eq,Parallel.lanes,Parallel.lane,Wire.emit]
  unfold main digestPort seedQuery finalQuery
  congr 5
  funext k
  by_cases h : decapBits k j <;> simp only [finish,h,ite_true,
    Parallel.compile,Wire.emit] <;> rfl

theorem seedQuery_write (z : Field p) :
    Function.Injective (fun r => (seedQuery p).write (r,z) (blank p 0)) := by
  have payload (r : Seed p) : ((seedQuery p).write (r,z) (blank p 0)).2.1 0 = g2Word p (r,z) := by
    funext i
    change (Function.update (fun _ : Fin 1 => fun _ => false) 0
      (QROM.wordXor (fun _ => false) (g2Word p (r,z)))) 0 i = _
    simp [QROM.wordXor]
  intro r s h
  have e := congrArg (fun x : Z => x.2.1 0) h
  simp only [payload] at e
  exact congrArg Prod.fst (g2Word_inj p e)

def init (p : Profile) : State (Source.Wires p 0) := EuclideanSpace.single (blank p 0) 1

theorem init_off (w : Z) (hw : w ≠ blank p 0) : init p w = 0 := by
  simp [init,hw]

theorem initial (g : G₁ p) : fixedQuery (digestPort p) g (init p) = init p := by
  ext w
  let f := digestPort p
  let u := g (f.address w)
  change init p ((f.write u).symm w) = init p w
  by_cases h : w = blank p 0
  · subst w
    rfl
  · exact (init_off _ (fun e => h ((((f.write u).symm_apply_eq).mp e).trans rfl))).trans (init_off w h).symm

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
abbrev Env (p : Profile) := Transport.View 1 1 (Field p) (Field p) (Salt p) (Seed p) (Body p)

theorem finish_score (V : Env p) (j : Fin (replyWidth p)) (k : Field p) (φ : State I)
    (off : ∀ w d, read w = true → φ (w,d) = 0) :
    Decision.value (Transport.realize V (finish j (some k)) []) φ =
      if decapBits (some k) j then ‖φ‖ ^ 2 else 0 := by
  unfold finish
  dsimp only
  split
  · rw [Transport.realize,Transport.realize,Decision.value,Decision.value]
    let U := Ports.work (X:=Derive p) (R:=Seed p) (localGate (p:=p) (w:=0) (.x 0))
    rw [← U.norm_map φ,PiLp.norm_sq_eq_of_L2 (fun _ : I => ℂ)]
    apply Finset.sum_subset (Finset.subset_univ _)
    rintro ⟨z,d⟩ _ h
    have hz : read z = false := by simpa using h
    let z' : Z := (view p 0).symm (((view p 0) z).1,Local.flip 0 z.2.2.2)
    have e : U φ (z,d) = φ (z',d) := by
      unfold U
      rw [Ports.work_apply]
      simp only [compute,WithLp.equiv_symm_apply,PiLp.toLp_apply,localGate,Local.run,
        LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.piLpCongrLeft_symm]
      rfl
    have hz' : read z' = true := by
      change (Local.flip 0 z.2.2.2) 0 = true
      simp [Local.flip,show z.2.2.2 0 = false from hz]
    rw [e,off _ _ hz',norm_zero,zero_pow (by decide)]
  · rw [Transport.realize,Decision.value]
    apply Finset.sum_eq_zero
    rintro ⟨z,d⟩ h
    have hz : read z = true := by simpa using h
    rw [off _ _ hz,norm_zero,zero_pow (by decide)]

theorem reference (ct : Source.Cipher p) (j : Fin (replyWidth p)) (T : Table p) (g : G₁ p)
    (V : Env p) :
    Decision.value (Transport.realize V
      (Wire.emit g (Parallel.compile (Source.run T (program ct j) (Source.start p 0 1))) Hist.empty) [])
      (emptyInit (init p)) =
      Decision.value (Transport.realize V (main ct j) []) (emptyInit (init p)) := by
  rw [lower,Transport.realize,Decision.value,Transport.realize,Decision.value,
    Physical.work_empty,Physical.work_empty]
  change Decision.value _ (emptyInit (fixedQuery (digestPort p) g (init p))) = _
  rw [initial]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Witness
