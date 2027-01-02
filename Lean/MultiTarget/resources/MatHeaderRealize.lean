import MatHeaderPlan
import UniformBridge

/-! Compare the generated physical plan to every completion of the hidden
tables. Challenge requests select the next unused slot of their own user. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open RewindAmplify QuantumChallengeCell QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable [NeZero u]

theorem realize (T : Table p) (xs : List (Opcode p)) (r : Cursors p w u) (g : G₁ p)
    (past : History p u c) (V : Transport.View u c (Field p) (Field p) (Salt p) (Seed p) (Body p))
    (hs : Supported xs) (l : List (GHS5.Slot u c)) :
    let y := decode (fun j => ((V.body j,V.salt j),V.ret j)) xs r past
    Transport.realize V (Wire.emit g (Parallel.compile (Source.run T xs r)) past) l =
      transcript Prod.fst T y.1 y.2 := by
  dsimp only
  induction xs generalizing r past l with
  | nil => rfl
  | cons op xs ih =>
    obtain ⟨ok,h⟩ := supported_cons.mp hs
    rewrite [Source.run,decode.eq_def]
    simp only
    split
    · exact ih _ _ h _
    · split
      · rewrite [Source.step,Parallel.compile,Wire.emit]
        split
        · rw [Transport.realize]
          exact ih _ _ h _
        · rfl
      · rename_i ne
        obtain ⟨x,s,a,b⟩ := advance_ok T (Source.run T xs) r op ok ne
        rewrite [a,b]
        cases x with
        | none => exact ih _ _ h _
        | some x =>
          rewrite [prepend,Parallel.compile,Wire.emit,Transport.realize,ih _ _ h l]
          rfl

open QuantumDecapInstrument.Sequence GHS5
variable (cx : Address (Derive p) a)
  (T : Table p) (g : G₁ p) (past : History p u c) (pk fb : Fin u → Field p)
  (enc : Field p → Field p → Seed p → Body p) (pad : Field p → Equiv.Perm (Field p))
  (src : List (Opcode p)) (hs : Supported src) (r : Cursors p w u)
  (unit : ‖(EuclideanSpace.single (Source.blank p w false) 1 : State (Wires p w))‖ = 1)
  (paired : Transport.Paired (Wire.emit g (Parallel.compile (Source.run T src r)) past)) {q d : ℕ}
  (cap : Bounded (Wire.emit g (Parallel.compile (Source.run T src r)) past) Finset.univ q q d)
  (s : GHS5.Slot u c → Salt p) (aux : Exchange.Coins (GHS5.Slot u c) (Field p) (Field p) (Salt p) (Body p))
  (body : GHS5.Slot u c → Body p) (h : Tape p) (m : GHS5.Slot u c → Field p)

include hs cx in
theorem columns :
    let y := decode (fun j => ((body j,s j),aux.2.2.2 j)) src r past
    Columns pk fb enc pad (Wire.emit g (Parallel.compile (Source.run T src r)) past)
      (EuclideanSpace.single (Source.blank p w false) 1) unit paired cap s aux body h T m
      (parse (size p w a (q+d) (spare p)) (Assembler.emit (listing p a (q+d) y.1 y.2))) := by
  intro y
  unfold Columns Transport.controller
  let V := Transport.context pk fb enc pad s aux body
  exact parts_from_transcript Prod.fst cx h T m y _ _
    (height T src r g past hs) (realize T src r g past V hs [])
    (Transport.fits V paired [] cap le_rfl) (empty_unit _ unit)

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
