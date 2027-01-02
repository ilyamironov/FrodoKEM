import AddressMeter

/-! Instrument the binary reader. Each successful legacy recovery contributes
its actual number of token records. All other fields use only the framed
bit passes. No second scan of the reconstructed operations is needed. -/
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
open Frodo.KEM (Profile)
open Simulation UniformCircuit
open UniformCircuit.Routine.Streaming.Box (pack plen)
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 420000
variable {p : Profile} {w : ℕ}
namespace Paid

def recover (p : Profile) (w g : ℕ) (bs : List Bool) : Option (Op p (w+1) × ℕ) := do
  let xs ← MatrixOracle.Demand.Binary.scan p bs.length bs
  let r := ingest g xs ({} : Reader p w)
  let op ← r.1.boot.head?
  return (op,xs.length)

theorem recover_ok (g : ℕ) (a : Op p (w+1)) :
    recover p w g (old a) = some (a,(Assembler.instruction a).length) := by
  unfold recover old
  rw [MatrixOracle.Demand.Binary.scan_encoded _
    _ (MatrixOracle.Demand.Binary.enough _ le_rfl)]
  simp only [Option.bind_eq_bind, Option.bind_some,ingest_exact]
  rw [Assembler.read_instruction]
  rfl

theorem recover_erases (p : Profile) (w g : ℕ) (bs : List Bool) :
    (recover p w g bs).map Prod.fst = Binary.recover p w bs := by
  unfold recover Binary.recover
  cases MatrixOracle.Demand.Binary.scan p bs.length bs with
  | none => rfl
  | some xs =>
    simp only [Option.bind_eq_bind,Option.bind_some,ingest_exact]
    cases (xs.foldl Reader.step ({} : Reader p w)).boot.head? <;> rfl

def records : Instr p (w+1) → ℕ
  | .legacy a => (Assembler.instruction a).length
  | _ => 0

def next (p : Profile) (w g : ℕ) : List Bool → Option (Instr p (w+1) × List Bool × ℕ)
  | false :: false :: r => some (.queryT,r,0)
  | false :: true :: r => some (.queryH,r,0)
  | true :: false :: r => do
    let (n,t) ← readNat r
    let (a,k) ← recover p w g (t.take n)
    return (.legacy a,t.drop n,k)
  | true :: true :: b :: r => do
    let (j,t) ← readPin p r
    let (n,u) ← readNat t
    if h : n < w+1 then some ((if b then .read j ⟨n,h⟩ else .write ⟨n,h⟩ j),u,0) else none
  | _ => none

theorem next_ok (g : ℕ) (a : Instr p (w+1)) (r : List Bool) :
    next p w g (line a ++ r) = some (a,r,records a) := by
  cases a with
  | queryT | queryH => rfl
  | legacy a =>
    change next p w g (true :: false :: ((natBits (old a).length ++ old a) ++ r)) = _
    rw [List.append_assoc]
    simp [next,recover_ok,records]
  | write i j | read j i =>
    simp [line,next,records,List.append_assoc,Nat.le_of_lt_succ i.isLt]

def loop (p : Profile) (w g : ℕ) : ℕ → List Bool → Option (List (Instr p (w+1)) × ℕ)
  | 0, bs => if bs.isEmpty then some ([],0) else none
  | k+1, bs => if bs.isEmpty then some ([],0) else do
    let (a,r,c) ← next p w g bs
    let (tail,d) ← loop p w g k r
    return (a::tail,c+d)

def count (xs : List (Instr p (w+1))) := (xs.map records).sum

theorem loop_ok (g : ℕ) (xs : List (Instr p (w+1))) (k : ℕ) (hk : (encode xs).length ≤ k) :
    loop p w g k (encode xs) = some (xs,count xs) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a gs ih =>
    have hp := line_pos a
    have eq : encode (a::gs) = line a ++ encode gs := List.flatMap_cons
    rw [eq,List.length_append] at hk
    have empty : (line a ++ encode gs).isEmpty = false := by
      simp only [List.isEmpty_eq_false_iff]
      intro e
      have h := congrArg List.length e
      rw [List.length_append,List.length_nil] at h
      omega
    cases k with
    | zero => omega
    | succ k =>
      rw [eq,loop,empty,ite_eq_right (by decide),next_ok]
      simp [ih k (by omega),count]

def readBlock (p : Profile) (w g : ℕ) (bs : List Bool) :
    Option (List (Instr p (w+1)) × List Bool × ℕ) := do
  let (word,r) ← unpack bs
  let (xs,k) ← loop p w g word.length word
  return (xs,r,k)

@[simp] theorem readBlock_frame (g : ℕ) (xs : List (Instr p (w+1))) (r : List Bool) :
    readBlock p w g (frame xs ++ r) = some (xs,r,count xs) := by
  simp [readBlock,frame,loop_ok g xs _ le_rfl]

def readProbes (p : Profile) (w g : ℕ) : ℕ → List Bool → Option (List (Probe p w) × List Bool × ℕ)
  | 0, r => some ([],r,0)
  | n+1, r => do
    let (a,r,j) ← readBlock p w g r
    let (b,r,k) ← readBlock p w g r
    let (c,r,h) ← readBlock p w g r
    let (cs,r,t) ← readProbes p w g n r
    return (⟨a,b,c⟩::cs,r,j+k+h+t)

def part (a : Probe p w) := count a.before + count a.test + count a.oracle

@[simp] theorem readProbes_ok (g : ℕ) (cs : List (Probe p w)) (r : List Bool) :
    readProbes p w g cs.length (cs.flatMap emitProbe ++ r) = some (cs,r,(cs.map part).sum) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [emitProbe,List.append_assoc,readProbes,ih,part]

def total (l : Listing p w) := count l.boot + (l.probes.map part).sum + count l.tail

def front (p : Profile) (w g : ℕ) (raw : List Bool) : Option (Listing p w × ℕ) := do
  let (n,r) ← readNat raw
  let (i,r) ← readNat r
  if h : i < w+1 then
    let (start,r,j) ← readBlock p w g r
    let (probes,r,k) ← readProbes p w g n r
    let (finish,r,t) ← readBlock p w g r
    if r.isEmpty then some (⟨start,probes,finish,⟨i,h⟩⟩,j+k+t) else none
  else none

@[simp] theorem front_emit (g : ℕ) (l : Listing p w) :
    front p w g (emit l) = some (l,total l) := by
  have e : readBlock p w g (frame l.tail) = some (l.tail,[],count l.tail) := by
    simpa using readBlock_frame g l.tail []
  simp [front,emit,List.append_assoc,Nat.le_of_lt_succ l.signal.isLt,e,total]

end Paid
end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Binary
