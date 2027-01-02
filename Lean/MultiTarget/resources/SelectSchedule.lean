import StreamOpcode
import ReaderObsArithmetic

/-! Uniform printer for the public selection schedule. Each run uses its
implicit loop index. Fetch and untest count up, test and unfetch count
down. The schedule contains neither packet literals nor private data. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.SelectSchedule
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open Frodo.KEM (Profile)
open MatrixOracle (Packet serial)
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 380000

inductive Tag
  | fetch | test | spread | record | unspread | untest | unfetch
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.fetch,.test,.spread,.record,.unspread,.untest,.unfetch}
  complete t := by cases t <;> decide

def schedule (u q : ℕ) : List Tag :=
  List.replicate u .fetch ++ (List.replicate (4*q+2) .test ++
    ([.spread,.record,.unspread] ++
      (List.replicate (4*q+2) .untest ++ List.replicate u .unfetch)))

theorem length (u q : ℕ) : (schedule u q).length = 2*u + 8*q + 7 := by
  simp only [schedule,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

def token : Tag → List Bool
  | .fetch => [false,false,false]
  | .test => [false,false,true]
  | .spread => [false,true,false]
  | .record => [false,true,true]
  | .unspread => [true,false,false]
  | .untest => [true,false,true]
  | .unfetch => [true,true,false]

def encode (xs : List Tag) := xs.flatMap token

def decode : List Bool → Option (List Tag)
  | [] => some []
  | false::false::false::xs => (decode xs).map (.fetch :: ·)
  | false::false::true::xs => (decode xs).map (.test :: ·)
  | false::true::false::xs => (decode xs).map (.spread :: ·)
  | false::true::true::xs => (decode xs).map (.record :: ·)
  | true::false::false::xs => (decode xs).map (.unspread :: ·)
  | true::false::true::xs => (decode xs).map (.untest :: ·)
  | true::true::false::xs => (decode xs).map (.unfetch :: ·)
  | _ => none

theorem decode_encode (xs : List Tag) : decode (encode xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change decode (token t ++ encode xs) = _
    cases t <;> simp [token,decode,ih]

theorem encoded_length (xs : List Tag) : (encode xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change (token t ++ encode xs).length = _
    rw [List.length_append,ih,List.length_cons,show (token t).length = 3 by cases t <;> rfl]
    omega

section
variable {X : ℕ → Type} {input : ∀ i, X i → List Bool} {d : ℕ}
    {u q : ∀ i, X i → List ℕ → ℕ}

private def batch (n : Counter input d u) (t : Tag) :
    Script input d (fun i x r => encode (List.replicate (u i x r) t)) :=
  (Script.cursor n (token t)).congr (by
    intros
    rw [encode,List.flatMap_def,List.map_replicate]
    rfl)

/-- The surrounding script may compute either public counter dynamically. -/
def script (users : Counter input d u) (clock : Counter input d q) :
    Script input d (fun i x r => encode (schedule (u i x r) (q i x r))) :=
  let slots := ((Counter.const 4).mul clock).add (Counter.const 2)
  let center := Script.fixed (input:=input) (d:=d) (encode [.spread,.record,.unspread])
  ((batch users .fetch).append ((batch slots .test).append
    (center.append ((batch slots .untest).append (batch users .unfetch))))).congr
      (by intros; simp only [schedule,encode,List.flatMap_append])
end

variable {p : Profile} {U C W : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)

def printer : Uniform (packetInput p U C true)
    (fun i _ => encode (schedule (U i) (a.uniform.time i))) :=
  let users : Counter (packetInput p U C true) 0 (fun i _ _ => U i) :=
    (Counter.unary sz.users 1).congr (by intros; rw [one_mul])
  let clock : Counter (packetInput p U C true) 0 (fun i _ _ => a.uniform.time i) :=
    (Counter.unary a.boundGen 1).congr (by intros; rw [one_mul])
  (script users clock).uniform

def space (i : ℕ) :=
  (printer a sz).space i (inputSize p (U i) (C i) + U i*(p.n*(p.n*p.d)))

theorem printed (i : ℕ) (z : Packet p (U i) (C i)) :
    let m := printer a sz
    let run := m.machine.run i (serial true z)
    decode (run (m.time i)).output = some (schedule (U i) (a.uniform.time i)) ∧
    (run (m.time i)).output.length = 3*(2*U i + 8*a.uniform.time i + 7) ∧
    ∀ k ≤ m.time i, (run k).space ≤ space a sz i := by
  intro m run
  have out : (run (m.time i)).output = encode (schedule (U i) (a.uniform.time i)) :=
    (m.generates i z).2
  rw [out,decode_encode,encoded_length,length]
  exact ⟨rfl,rfl,fun _ hk => m.space_bound i z (MatrixOracle.serial_exact true z).le hk⟩

theorem polynomial :
    Poly (printer a sz).time ∧ Poly (space a sz) ∧
      Poly (fun i => 3*(2*U i + 8*a.uniform.time i + 7)) := by
  obtain ⟨hu,hc⟩ := sz.polynomial
  exact ⟨(printer a sz).polynomial,
    (printer a sz).space_poly ((inputSize_poly p hu hc).add (hu.mul (Poly.const _))),
    (Poly.const 3).mul ((((Poly.const 2).mul hu).add
      ((Poly.const 8).mul a.uniform.polynomial)).add (Poly.const 7))⟩

end
end Frodo.Security.SeedOnly.UniformGate.Free.SelectSchedule
