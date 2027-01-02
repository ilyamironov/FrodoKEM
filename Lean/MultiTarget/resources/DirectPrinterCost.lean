import DirectPrinterDemo

/-! Exact primitive charges on the program parsed from the machine
output. Fixed gates include the empty-block identities, test cleanup,
and both visits to every padded probe cell. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct.Series
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit UniformCircuit.Routine
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

open PrivateCoins Assembly

variable {w : ℕ} {p : Profile} (v x y : ℕ)

def Kind.price (x y : ℕ) : Kind → ℕ
  | .expand => x
  | _ => y

def toll (a : Op p w) := a.lower.weighted v x y

theorem block_price (l : List (Op p w)) :
    (block l).weighted v x y = (l.map (toll v x y)).sum + y := by
  induction l with
  | nil => change y = 0+y; simp
  | cons a l ih =>
    rw [block,Program.weighted,ih,List.map_cons,List.sum_cons,add_assoc]
    rfl

theorem local_price (l : List (Local (Header p) w)) :
    ((l.map Op.localGate).map (toll v x y)).sum = l.length * y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rfl

variable (p) (s : List Kind) (n : ℕ)

theorem part_price (j : Fin n) :
    ((part p s n j).map (toll v x y)).sum = (s.map (Kind.price x y)).sum + 16*y := by
  have h : toll v x y ∘ Kind.target p (i p s n) = Kind.price x y := by
    funext a; cases a <;> rfl
  rw [part,List.map_append,List.map_append,List.map_map,h,List.sum_append,List.sum_append,
    local_price,List.map_singleton,List.sum_singleton]
  change _ + y + 15*y = _
  ring

theorem boot_price :
    (block (listing p s n).boot).weighted v x y =
      n*((s.map (Kind.price x y)).sum + 16*y) + y := by
  rw [block_price,listing]
  simp only [List.map_flatten,List.sum_flatten,List.map_ofFn,Function.comp_def,
    part_price,List.ofFn_const,List.sum_replicate,Nat.nsmul_eq_mul]

theorem padding (k : Fin (w+1)) :
    (Assembler.cell (p:=p) ⟨[],[],[],k⟩).cost v x y = 4*y := by
  change y+2*y+y = 4*y
  ring

theorem script_price (t : ℕ) :
    ((Assembler.script (listing p s n)).compile t).program.weighted v x y =
      n*(s.map (Kind.price x y)).sum + (16*n+20*g s n+7)*y := by
  rw [Assembly.Script.compile_cost,Assembler.script,boot_price]
  have tail : (block (p:=p) (w:=last p s n+1) []).weighted v x y = y := rfl
  simp only [tail,listing,List.map_replicate,List.sum_replicate,Nat.nsmul_eq_mul,
    List.length_replicate]
  erw [padding p v x y (Fin.last (last p s n))]
  ring

variable {u c : ℕ → ℕ} (sz : Sizes u c)

theorem charged (A : MatrixOracle.Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    ((schedule p s sz).fromMachine (probes (source p u s) n) n A z).program.weighted v x y =
      n*(s.map (Kind.price x y)).sum + (16*n+20*g s n+7)*y := by
  rw [MatrixOracle.Schedule.fromMachine_eq, MatrixOracle.Schedule.code, MatrixOracle.Schedule.build_eq,
    emitted, Assembler.parse_emit]
  exact script_price _ _ _ _ _ _ _

theorem queries (A : MatrixOracle.Oracle p) (z : Wire.PublicData p (u n) (c n)) (h : PrivateCoins.Tape p) :
    let program := ((schedule p s sz).fromMachine (probes (source p u s) n) n A z).program
    (program.lower h).queries = n*(s.map (Kind.price 1 0)).sum ∧
      program.calls = 0 ∧ (schedule p s sz).rowCalls n = 0 := by
  dsimp only
  rw [Shared.Circuit.queries,Program.weighted_lower,Program.weighted_calls,
    charged p 0 1 0,charged p 1 0 0]
  have zero : (s.map (Kind.price 0 0)).sum = 0 := by
    induction s with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,ih,Nat.add_zero]
      cases a <;> rfl
  simp only [zero,Nat.mul_zero,Nat.add_zero,true_and]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Direct.Series
