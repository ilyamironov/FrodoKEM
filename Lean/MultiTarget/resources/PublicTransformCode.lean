import PublicGenBlock
import ReaderPublic
namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
namespace Transform
open UniformCircuit.Routine.Streaming
open Joint.Switch.Focus (missing fields reverseTag fields_dagger RawGate challenge Challenge)
open Source.Adaptive
open Source.Adaptive.Readout (Rank)
open Source.Adaptive.Readout.Bennett (Bin gateCodes)
open Source.Adaptive.Readout.PackedDetector (A F)
open Assembler (literal)
variable {p : Profile} {w u c n : ℕ} {I J : Type}

/-! A postorder traversal of a Bennett formula. Each temporary address
is absolute. The numeric traversal agrees with the local gates before
and after reversing the computation. -/
abbrev Tree := Readout.Bennett.Formula

def flip (p : Profile) (i : ℕ) : RawGate p := (i,0,0,literal .flip)
def cx (p : Profile) (i j : ℕ) : RawGate p := (i,j,0,literal .cx)
def ccx (p : Profile) (i j k : ℕ) : RawGate p := (i,j,k,literal .ccx)
def join (p : Profile) (a b t : ℕ) : Bin → List (RawGate p)
  | .and => [ccx p a b t]
  | .or => [cx p a t, cx p b t, ccx p a b t]
  | .eq => [cx p a t, cx p b t, flip p t]

def code (p : Profile) (src : I → ℕ) : Tree I → ℕ → List (RawGate p)
  | .var a, k => [cx p (src a) k]
  | .bit b, k => if b then [flip p k] else []
  | .join g l r, k =>
    let a := l.last k
    let b := r.last (a+1)
    code p src l k ++ code p src r (a+1) ++ join p a b (b+1) g

theorem join_eq (p : Profile) (a b t : Fin (n+1)) (g : Bin) :
    (gateCodes (Header p) a b t g).map fields = join p a.val b.val t.val g := by
  cases g <;> rfl

open Readout.Bennett.Formula (nodes last last_succ)
theorem getCode (B : StructExpr.Bank I (n+1)) (p : Profile) (base : ℕ)
    (f : Tree I) (k : ℕ) (hp : ∀ j < k+f.nodes, (B.pos j).val = base+j) :
    (f.codes B (Header p) k).map fields =
      code p (fun i => (B.src i).val) f (base+k) := by
  induction f generalizing k with
  | var a =>
    change [cx p (B.src a).val (B.pos k).val] = [cx p (B.src a).val (base+k)]
    rw [hp k (Nat.lt_succ_self _)]
  | bit b =>
    cases b
    · rfl
    · change [flip p (B.pos k).val] = [flip p (base+k)]
      rw [hp k (Nat.lt_succ_self _)]
  | join op l r hl hr =>
    rw [Readout.Bennett.Formula.codes,List.map_append,List.map_append,join_eq,code]
    have a := l.pos
    have b := r.pos
    unfold nodes at hp
    have t := l.last_succ k
    have e := r.last_succ (l.last k+1)
    rw [hl k (fun j hj => hp j (by omega)),hr _ (fun j hj => hp j (by omega)),
      hp (l.last k) (by omega),hp (r.last (l.last k+1)) (by omega),
      hp (r.last (l.last k+1)+1) (by omega)]
    simp only [last,Nat.add_assoc]

def finish (p : Profile) (src : I → ℕ) (f : Tree I) (base dst : ℕ) :=
  let a := code p src f base
  a ++ [cx p (f.last base) dst] ++ a.reverse.map (Indexed.replace reverseTag)

theorem getFinish (B : StructExpr.Bank I (n+1)) (p : Profile) (base : ℕ)
    (f : Tree I) (hp : ∀ j < f.nodes, (B.pos j).val = base+j) :
    (f.bennettXorCodes B (Header p)).map fields =
      finish p (fun i => (B.src i).val) f base B.dst.val := by
  have hv := getCode B p base f 0 (by simpa only [Nat.zero_add] using hp)
  have top : (B.pos (f.last 0)).val = f.last base := by
    rw [hp _ (by have h := f.pos; unfold last; omega),last,last,Nat.zero_add]
  have rev (ls : List (Local (Header p) (n+1))) :
      (ls.reverse.map Local.dagger).map fields =
        (ls.map fields).reverse.map (Indexed.replace reverseTag) := by
    rw [List.map_map,← List.map_reverse,List.map_map]
    exact List.map_congr_left (fun g _ => fields_dagger g)
  change ((_ ++ [Local.cx _ _] ++ List.map Local.dagger (List.reverse _))).map fields = _
  rw [List.map_append,List.map_append,rev,hv,Nat.add_zero base]
  change _ ++ [cx p (B.pos (f.last 0)).val B.dst.val] ++ _ = _
  rw [top]
  rfl

def rename (e : I → J) : Tree I → Tree J
  | .var a => .var (e a)
  | .bit v => .bit v
  | .join g l r => .join g (rename e l) (rename e r)

theorem rename_nodes (e : I → J) (f : Tree I) : (rename e f).nodes = f.nodes := by
  induction f <;> simp_all only [rename,nodes]

theorem rename_code (p : Profile) (src : J → ℕ) (e : I → J) (f : Tree I) (k : ℕ) :
    code p src (rename e f) k = code p (src ∘ e) f k := by
  induction f generalizing k <;> simp_all only [rename,code,last,rename_nodes,Function.comp_apply]

end Transform
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
