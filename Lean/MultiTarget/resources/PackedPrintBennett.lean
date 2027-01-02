import PackedPrintGates
import PackedBennettDevice

/-! Uniform generation of the very same reversible XOR program used by
the verified Bennett device. Wire locations can depend on the packet
and the enclosing sweep indices. Every gate in the reversed adjoint is
printed and charged separately. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)
open QuantumSparseStorage.Reversible Physical.HeaderGate
open Source.Adaptive.Readout.Bennett
open Structural.Control (undo)

structure Wiring (I : Type) (p : Profile) (u c w : ℕ → ℕ) (d : ℕ) (Γ : Scope) where
  src : I → Pin p u c w d Γ
  dst : Pin p u c w d Γ
  pos : ℕ → Pin p u c w d Γ

namespace Wiring
variable {I : Type} {d : ℕ} {Γ : Scope}
variable (a : Wiring I p u c w d Γ)

def bank (n : ℕ) (z : Packet p (u n) (c n)) (r : List ℕ) (cap : ℕ) :
    StructExpr.Bank I (w n+1) :=
  ⟨fun i => (a.src i).wire n z r,a.dst.wire n z r,fun i => (a.pos i).wire n z r,cap⟩

def primitive (x y z : Pin p u c w d Γ) : Bin → List (Gate p u c w d Γ)
  | .and => [.ccx x y z]
  | .or => [.cx x z,.cx y z,.ccx x y z]
  | .eq => [.cx x z,.cx y z,.x z]

def schedule : Formula I → ℕ → List (Gate p u c w d Γ)
  | .var i, k => [.cx (a.src i) (a.pos k)]
  | .bit v, k => if v then [.x (a.pos k)] else []
  | .join g l r, k =>
    let i := l.last k
    let j := r.last (i+1)
    schedule l k ++ schedule r (i+1) ++ primitive (a.pos i) (a.pos j) (a.pos (j+1)) g

def program (f : Formula I) : List (Gate p u c w d Γ) :=
  let evalG := a.schedule f 0
  evalG ++ [.cx (a.pos (f.last 0)) a.dst] ++ evalG.reverse.map Gate.adj

theorem schedule_ok (f : Formula I) (n : ℕ) (z : Packet p (u n) (c n)) (r : List ℕ)
    (k cap : ℕ) :
    (a.schedule f k).map (Gate.localAt n z r) = f.codes (a.bank n z r cap) (Header p) k := by
  induction f generalizing k with
  | var => rfl
  | bit b => cases b <;> rfl
  | join g l h ih jl =>
    simp only [schedule,Formula.codes,List.map_append,ih,jl]
    cases g <;> rfl

theorem program_ok (f : Formula I) (n : ℕ) (z : Packet p (u n) (c n)) (r : List ℕ) :
    Gate.realize (a.program f) n z r =
      f.bennettXorCodes (a.bank n z r f.nodes) (Header p) := by
  have eq : Gate.localAt (d:=d) (Γ:=Γ) (w:=w) (u:=u) (c:=c) n z r ∘ Gate.adj =
      Local.dagger ∘ Gate.localAt n z r := funext (Gate.adj_local n z r)
  simp only [Gate.realize,program,Formula.bennettXorCodes,undo,
    List.map_append,List.map_reverse,
    schedule_ok a f n z r 0 f.nodes]
  rw [List.map_map,eq,← List.map_map,a.schedule_ok f n z r 0 f.nodes]
  rfl

theorem schedule_length (f : Formula I) (k : ℕ) :
    (a.schedule f k).length ≤ 3*f.nodes := by
  induction f generalizing k with
  | var => simp [schedule,Formula.nodes]
  | bit x => cases x <;> simp [schedule,Formula.nodes]
  | join op l r ih jh =>
    have := ih k
    have := jh (l.last k+1)
    cases op <;> simp only [schedule,primitive,List.length_append,List.length_cons,
      List.length_nil,Formula.nodes] <;> omega

theorem length_le (f : Formula I) : (a.program f).length ≤ 6*f.nodes+1 := by
  have le := a.schedule_length f 0
  simp only [program,List.length_append,List.length_cons,List.length_nil,
    List.length_map,List.length_reverse]
  omega

def emit (f : Formula I) (width : Ticker d w) :
    At p u c d Γ (fun n z r =>
      ins ((f.bennettXorCodes (a.bank n z r f.nodes) (Header p)).map Op.localGate)) :=
  (Gate.compile width (a.program f)).congr (by
    intro n z r _
    rw [Gate.instructions,a.program_ok])

theorem emit_meter (f : Formula I) (width : Ticker d w) (n R : ℕ) :
    (a.emit f width).meter n R ≤ (6*f.nodes + 1) *
      issuePrice p (Gate.peak n R (a.program f)) (width.cap n R) + Layer.fixedCost p 0 :=
  (Gate.compile_meter (a.program f) width n R _ le_rfl).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (a.length_le f)) _)

/-- A single theorem connects the printed bits to the clean XOR semantics. -/
theorem run (f : Formula I) (width : Ticker d w)
    (n : ℕ) (z : Packet p (u n) (c n)) (r : List ℕ) (ok : Γ n r)
    (good : StructExpr.Good (a.bank n z r f.nodes)) (x : Word (w n+1))
    (fresh : StructExpr.Fresh (a.bank n z r f.nodes) 0 x) :
    let gs := Gate.realize (a.program f) n z r
    let B := a.bank n z r f.nodes
    (a.emit f width).bits n z r = encode (ins (gs.map Op.localGate)) ∧
    StructExpr.Goes gs x (put x B.dst (f.eval (x ∘ B.src))) := by
  dsimp only
  rw [a.program_ok]
  refine ⟨((a.emit f width).spec n z r ok).1,f.ok _ _ good _ fresh ?_⟩
  have := f.pos
  change 0+(f.nodes-1) < f.nodes
  omega

end Wiring
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
