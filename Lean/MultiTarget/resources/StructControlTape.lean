import StructControlLocal
import UniformTariff
import QAssembler

/-! Control a whole local tape. We use the existing unary-cursor parser
and account separately for primitives inside a header operation. -/
namespace Frodo.Security.SeedOnly.UniformGate.Structural.Control
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind Simulation
open Frodo.KEM (Profile)
open Physical HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {H I : Type} {n w u k : ℕ}


def compileAll (gs : List (Local H n)) := gs.flatMap compile

theorem compileAll_len (gs : List (Local H n)) :
    (compileAll gs).length ≤ 15 * gs.length := by
  induction gs with
  | nil => simp [compileAll]
  | cons g gs ih =>
    rw [compileAll,List.flatMap_cons,←compileAll,List.length_append,List.length_cons]
    have := length_le g
    omega

def cost (a : ℕ) (gs : List (Local H n)) := (gs.map (Local.gates a)).sum

@[simp] theorem cost_cat (a : ℕ) (gs hs : List (Local H n)) :
    cost a (gs ++ hs) = cost a gs + cost a hs := by simp [cost]

theorem cost_compile (a : ℕ) (g : Local H n) : cost a (compile g) ≤ 15 * g.gates a := by
  cases g <;> simp [cost,compile,controlledH,turn,undo,mark,Local.dagger,Local.gates,localRate] <;>
    try omega
  split <;> simp [Local.gates]

theorem cost_all (a : ℕ) (gs : List (Local H n)) :
    cost a (compileAll gs) ≤ 15 * cost a gs := by
  induction gs with
  | nil => simp [compileAll,cost]
  | cons g gs ih =>
    rw [compileAll,List.flatMap_cons,←compileAll,cost_cat]
    have := cost_compile a g
    have hc : cost a (g :: gs) = g.gates a + cost a gs := by simp [cost]
    omega

variable [Fintype H] [Fintype I]

theorem all_ok (e : Bool) (gs : List (Local H n)) :
    Along (tag e false) (if e then chain gs else LinearIsometryEquiv.refl ℂ _)
      (chain (compileAll gs)) := by
  induction gs with
  | nil => cases e <;> exact fun _ _ h => h
  | cons g gs ih =>
    rw [compileAll,List.flatMap_cons,←compileAll,chain_cat]
    cases e <;> exact (local_ok _ g).then_gate ih

theorem nest {J : Type} [Fintype J] {f : I → J} {g : J → H} {U : Unitary I}
    {V : Unitary J} {Z : Unitary H} (a : Along f U V) (b : Along g V Z) :
    Along (g ∘ f) U Z := by
  intro s t eq x
  let v : State J := WithLp.toLp 2 (fun j => t (g j))
  exact (b v t (fun _ => rfl) (f x)).trans (a s v eq x)

open PrivateCoins
def listing (gs : List (Local (Header p) (n+1))) : Assembler.Listing p n :=
  ⟨gs.map Op.localGate,[],[],0⟩

def tokens (gs : List (Local (Header p) (n+1))) := Assembler.emit (listing gs)

theorem tokens_le (gs : List (Local (Header p) (n+1))) :
    (tokens gs).length ≤ (3*n+6)*(gs.length+1) := by
  simpa only [tokens,Assembler.size,listing,List.length_map,List.length_nil,List.map_nil,
    List.sum_nil,Nat.add_zero] using Assembler.emit_le (listing gs)

theorem block_eq (h : Tape p) (T : Table p) (l : List (Local (Header p) n))
    (v : State (Register p n)) : Assembly.gate h T (block (l.map Op.localGate)) v = chain l v := by
  induction l generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (g.run v)

theorem parsed (h : Tape p) (T : Table p) (gs : List (Local (Header p) (n+1))) :
    Assembly.gate h T (parse n (tokens gs)).boot = chain gs := by
  rw [tokens,Assembler.parse_emit]
  ext v x
  exact congrArg (fun y : State (Register p (n+1)) => y x) (block_eq h T gs v)

theorem physical_eq (q : ℕ) (gs : List (Local (Header p) n)) :
    blockPhysical q (gs.map Op.localGate) = cost (portWidth p) gs + 1 := by
  simp only [blockPhysical,cost,List.map_map]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Structural.Control
