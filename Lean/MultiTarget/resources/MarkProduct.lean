import MarkDot
import MarkSample

/-! The two matrix comparisons in the slot test, compiled from bit
expressions. Each inner product uses a balanced addition tree. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open NormalForm.BitCircuit
open Source.Adaptive.Readout (Rank anyOf any_eval any_size both either eqBit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile}
local notation "B" => Word.Bus (Pin p) p.d
local notation "coeff" => Fin (2^p.d)

def randomRow (i : Fin 8) (j : Fin p.n) : B := noise (index (p:=p) i j false)
def matRow (j : Fin p.n) (i : Fin p.n) : B := fun k => .var (.matrix i j k)
def keyRow (j : Fin 8) (i : Fin p.n) : B := fun k => .var (.key i j k)
def lhs (i : Fin 8) (j : Fin p.n) : B := fun k => .var (.left i j k)
def rhs (i j : Fin 8) : B := fun k => .var (.right i j k)

def left (i : Fin 8) (j : Fin p.n) : B :=
  Word.add (Word.dot (randomRow i) (matRow j)) (noise (index (p:=p) i j true))

def right (i j : Fin 8) : B :=
  Word.add (Word.add (Word.dot (randomRow i) (keyRow j)) (noise (tailIndex p i j)))
    (message i j)

def result (r : Input p) := MatrixOracle.fromRow r.matrix r.key
  (RowCheck.unpack p r.slot).2.1 (Arithmetic.response p r.reply)

variable (r : Input p)
local notation "hold" => Word.Holds (pins r)
local notation "raw₀" => Arithmetic.response p r.reply
local notation "X₀" => AlgebraicIetf.ofWords (Ietf.SampleMatrix p raw₀ 0 p.d 8 p.n)

theorem random_holds (i : Fin 8) (j : Fin p.n) :
    hold (randomRow i j) (X₀ i j) := sample_holds r i j false

theorem mat_holds (j i : Fin p.n) : hold (matRow j i) (r.matrix i j) :=
  fun _ => rfl

theorem key_holds (j : Fin 8) (i : Fin p.n) : hold (keyRow j i) (r.key.B i j) :=
  fun _ => rfl

theorem left_holds (i : Fin 8) (j : Fin p.n) :
    hold (left i j) ((result r).B' i j) :=
  (Word.dot_holds (random_holds r i) (mat_holds r j)).add (sample_holds r i j true)

theorem right_holds (i j : Fin 8) :
    hold (right i j) ((result r).C i j) :=
  ((Word.dot_holds (random_holds r i) (key_holds r j)).add (tail_holds r i j)).add
    (message_holds r i j)

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark
