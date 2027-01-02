import ReaderWindow
import StreamPacket
import MatRowIndex

/-! Access at arbitrary user and challenge counts. An out-of-range
operand selects row zero. The decoder is a fixed-profile finite function
of one window, with the offset computed by the register machine. -/
namespace Frodo.Security.SeedOnly.UniformGate
open private Block Block.bank Block.width Block.write Block.size Block.inj key byteBlock piece contents
  from UniformInput
namespace Routed.Joint.Switch.Focus
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
open MatrixOracle (Packet serial encodeCache)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 7500

variable {p : Profile} {u c d : ℕ}
  {U C : ℕ → ℕ} {f g : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

private def code {α : Type} (b : Block α) (a : α) :=
  segment (Block.width b) (Block.write b a) 0

private theorem inj {α : Type} (b : Block α) : Function.Injective (code b) :=
  segment_injective _ (Block.size b) (Block.inj b)

private theorem right {xs ys : List Bool} {a m : ℕ} (h : xs.length = a) (i : ℕ) :
    segment m (xs ++ ys) (a+i) = segment m ys i := by
  subst a
  exact segment_right i

private theorem inRange {n : ℕ} (i : Fin n) (k : ℕ) :
    i.val*k+k ≤ n*k := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

private theorem key_eq (x : Packet p u c) (i : Fin u) :
    segment (8*p.pkBytes) (serial true x) (i.val*(8*p.pkBytes)) =
      code (key p) (x.1.keys i) := by
  change segment _ (publicInput x.1 ++ List.ofFn (encodeCache p u x.2)) _ = _
  rw [publicInput]
  have le := inRange i (8*p.pkBytes)
  rw [segment_left _ (by rw [List.length_append,sourceInput_exact];omega),
    segment_left _ (by rw [sourceInput_exact];exact le)]
  exact segment_bank _ (Block.size (key p)) _ i

private theorem fallback_eq (x : Packet p u c) (i : Fin u) :
    segment (8*p.secBytes) (serial true x) (u*(8*p.pkBytes)+i.val*(8*p.secBytes)) =
      code (byteBlock p.secBytes) (x.1.fallback i) := by
  change segment _ (publicInput x.1 ++ List.ofFn (encodeCache p u x.2)) _ = _
  have le := inRange i (8*p.secBytes)
  rw [segment_left _ (by rw [publicInput_exact,inputSize];omega),
    publicInput,right (sourceInput_exact _),segment_left _ (by
      rw [Block.size]
      exact le)]
  exact segment_bank _ (Block.size (byteBlock p.secBytes)) _ i

abbrev Challenge (p : Profile) := Salt p × Field p × Field p × Body p × Field p

def challenge (x : Packet p u c) (i : Fin u) (j : Fin c) : Challenge p :=
  (x.1.salt (i,j),x.1.pads.1 (i,j),x.1.pads.2 (i,j),x.1.body (i,j),x.1.candidate (i,j))

private theorem challenge_eq (x : Packet p u c) (i : Fin u) (j : Fin c) :
    segment (challengeSize p) (serial true x)
      (u*(8*p.pkBytes)+(u*(8*p.secBytes)+(i.val*(c*challengeSize p)+j.val*challengeSize p))) =
        code (piece p) (challenge x i j) := by
  change segment _ (publicInput x.1 ++ List.ofFn (encodeCache p u x.2)) _ = _
  have h := inRange i (c*challengeSize p)
  have l := inRange j (challengeSize p)
  rw [segment_left _ (by rw [publicInput_exact,inputSize];omega),publicInput,
    right (sourceInput_exact _),right (show (Block.write (Block.bank (byteBlock p.secBytes) u) x.1.fallback).length = u*(8*p.secBytes) from (Block.size (Block.bank (byteBlock p.secBytes) u) _))]
  refine (segment_inner (segment_bank _ (Block.size (Block.bank (piece p) c)) (contents x.1) i) l).trans ?_
  exact segment_bank _ (Block.size (piece p)) (contents x.1 i) j

def matrixCode (p : Profile) (m : MatrixOracle.Matrix p) :
    Fin (p.n*(p.n*p.d)) → Option Bool :=
  fun j => some (encodeCache p 1 (fun _ => m) (finProdFinEquiv (0,j)))

theorem matrixCode_injective (p : Profile) : Function.Injective (matrixCode p) := by
  intro m n e
  have eq : encodeCache p 1 (fun _ => m) = encodeCache p 1 (fun _ => n) := by
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [Subsingleton.elim i 0]
    exact Option.some.inj (congrFun e k)
  exact congrFun ((encodeCache p 1).injective eq) 0

theorem matrix_eq (x : Packet p u c) (i : Fin u) :
    segment (p.n*(p.n*p.d)) (serial true x) (inputSize p u c + i.val*(p.n*(p.n*p.d))) =
      matrixCode p (x.2 i) := by
  change segment _ (publicInput x.1 ++ List.ofFn (encodeCache p u x.2)) _ = _
  rw [right (publicInput_exact _)]
  funext j
  have eq : encodeCache p u x.2 (finProdFinEquiv (i,j)) =
      encodeCache p 1 (fun _ => x.2 i) (finProdFinEquiv (0,j)) := by
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective b
    exact (MatrixOracle.encodeCache_at x.2 i a k l).trans
      (MatrixOracle.encodeCache_at (fun _ : Fin 1 => x.2 i) 0 a k l).symm
  have e : i.val*(p.n*(p.n*p.d))+j.val = (finProdFinEquiv (i,j)).val := by
    change _ = j.val+(p.n*(p.n*p.d))*i.val
    rw [Nat.add_comm,Nat.mul_comm i.val]
  simp only [segment,e,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,j)).isLt,
    Fin.eta,eq,matrixCode]

variable [∀ n, NeZero (U n)] (i : Counter (packetInput p U C true) d f) (sz : Sizes U C)

def keyAt : Read (packetInput p U C true) d (fun n x r =>
    x.1.keys (index0 (U n) (f n x r))) := by
  letI : Nonempty (Pub p) := ⟨⟨Vector.replicate _ 0,fun _ _ => 0⟩⟩
  exact window (fun q => packetAt true q) ((safe i sz.users).mul (Counter.const (8*p.pkBytes)))
    (code (key p)) (inj _) _ (fun _ x _ => key_eq x _)

def fallbackAt : Read (packetInput p U C true) d (fun n x r =>
    x.1.fallback (index0 (U n) (f n x r))) := by
  letI : Nonempty (Field p) := ⟨Vector.replicate _ 0⟩
  let start : Counter (packetInput p U C true) d (fun n _ _ => U n*(8*p.pkBytes)) :=
    (Counter.unary sz.users (8*p.pkBytes)).congr (fun _ _ _ _ => Nat.mul_comm _ _)
  exact window (fun q => packetAt true q)
    (start.add ((safe i sz.users).mul (Counter.const (8*p.secBytes))))
    (code (byteBlock p.secBytes)) (inj _) _ (fun _ x _ => fallback_eq x _)

def challengeAt [∀ n, NeZero (C n)] (j : Counter (packetInput p U C true) d g) :
    Read (packetInput p U C true) d (fun n x r =>
      challenge x (index0 (U n) (f n x r)) (index0 (C n) (g n x r))) := by
  letI : Nonempty (Challenge p) :=
    ⟨Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0,
      ⟨fun _ _ => 0,fun _ _ => 0⟩,Vector.replicate _ 0⟩
  let num : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
    (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)
  let col : Counter (packetInput p U C true) d (fun n _ _ => C n*challengeSize p) :=
    (Counter.unary sz.caps (challengeSize p)).congr (fun _ _ _ _ => Nat.mul_comm _ _)
  let position := ((safe i sz.users).mul col).add ((safe j sz.caps).mul (Counter.const (challengeSize p)))
  let off := (num.mul (Counter.const (8*p.pkBytes))).add
    ((num.mul (Counter.const (8*p.secBytes))).add position)
  exact window (fun q => packetAt true q) off (code (piece p)) (inj _) _
    (fun _ x _ => challenge_eq x _ _)

def matrixAt : Read (packetInput p U C true) d (fun n x r =>
    x.2 (index0 (U n) (f n x r))) := by
  letI : Nonempty (MatrixOracle.Matrix p) := ⟨fun _ _ => 0⟩
  let num : Counter (packetInput p U C true) d (fun n _ _ => U n) :=
    (Counter.unary sz.users 1).congr (fun _ _ _ _ => one_mul _)
  let col : Counter (packetInput p U C true) d (fun n _ _ => C n*challengeSize p) :=
    (Counter.unary sz.caps (challengeSize p)).congr (fun _ _ _ _ => Nat.mul_comm _ _)
  let start := (num.mul (Counter.const (8*p.pkBytes))).add
    ((num.mul (Counter.const (8*p.secBytes))).add (num.mul col))
  exact window (fun q => packetAt true q)
    (start.add ((safe i sz.users).mul (Counter.const (p.n*(p.n*p.d)))))
    (matrixCode p) (matrixCode_injective _) _ (fun _ x _ => matrix_eq x _)

end
end Routed.Joint.Switch.Focus
end Frodo.Security.SeedOnly.UniformGate
