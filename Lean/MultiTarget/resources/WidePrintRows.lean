import WidePrintOffsets

/-! One executable binary user-row routine, reused exactly U times.
The row stages a key, samples the private primitive response bits in
reverse order, erases the response, and restores the physical header. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Physical.Suffix
open MatrixOracle.Packed
open Assembler (ins literal)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}
open UniformCircuit.Routine
open Streaming (atReg)
open Streaming.Box (Unary)
open Layer (fixed fixedCost loopCap)
variable {U C W : ℕ → ℕ} {d : ℕ} {Γ : Scope}

def headMove (p : Profile) (a : Unary W) (b : Unary U) : RowAt p U C d Γ
    (fun n _ _ => moves p (raw p (W n)+fieldWidth p*U n)) :=
  ((prefixMove p a).append (times p b (fieldWidth p))).congr (by
    intro n _ _ _
    simp only [moves,units,List.replicate_add,List.append_assoc])

def loadKey (p : Profile) (a : Unary W) (b : Unary U) : RowAt p U C d Γ
    (fun n z r => requestWord (raw p (W n)+fieldWidth p*U n) (publicKey z (atReg 1 r))) :=
  let move := headMove (C:=C) (d:=d) (Γ:=Γ) p a b
  let x := (move.append (fixed [literal .flip])).append (fixed [literal .reset])
  let k := (move.append (keySwap p)).append (fixed [literal .reset])
  (x.append k).append x

def tapMove (a : Unary W) (b : Unary U) (j : Fin (fieldWidth p)) : RowAt p U C d Γ
    (fun n _ r => moves p (raw p (W n)+(j.val+fieldWidth p*atReg 1 r))) :=
  (((prefixMove p a).append (fixed (units p j.val))).append (rowSkip p b)).congr (by
    intro n _ _ _
    simp only [moves,units,List.replicate_add,List.append_assoc])

def readSlice (a : Unary W) (b : Unary U) :
    (xs : List (Fin (fieldWidth p))) → RowAt p U C d Γ
      (fun n _ r => taps p (raw p (W n)) (atReg 1 r) xs)
  | [] => fixed []
  | j::xs =>
    let h := tapMove (C:=C) (d:=d) (Γ:=Γ) a b j
    ((h.append (fixed [tapToken p j])).append (fixed [literal .reset])).append (readSlice a b xs)

def row (p : Profile) (a : Unary W) (b : Unary U) : RowAt p U C d Γ
    (fun n z r => digestWord z (raw p (W n)) (atReg 1 r)) :=
  let req := loadKey (C:=C) (d:=d) (Γ:=Γ) p a b
  let hash := fixed (p:=p) (u:=U) (c:=C) (d:=d+2) (Γ:=scope Γ U) [literal .hash,literal .reset]
  let read := readSlice (p:=p) (C:=C) (d:=d) (Γ:=Γ) a b (List.finRange _).reverse
  (((req.append hash).append read).append hash).append req

def bank (p : Profile) (a : Unary W) (b : Unary U) : At p U C d Γ
    (fun n z _ => ins (pre z (W n))) :=
  (Layer.loop b 1 (row (C:=C) (d:=d) (Γ:=Γ) p a b)).congr (by
    intro n z r _
    rw [Streaming.Script.iterations_ofFn _ _ _ _ (digestWord z (raw p (W n))) (by intros;rfl),
      pre_words,one_mul,List.flatMap_def,List.finRange,List.map_ofFn]
    simp only [Nat.zero_add]
    rfl)

def headPrice (p : Profile) (a : Unary W) (b : Unary U) (i R : ℕ) :=
  prefixPrice p a i R + loopCap b (fieldWidth p) i R (fixedCost p 1)

def loadPrice (p : Profile) (a : Unary W) (b : Unary U) (i R : ℕ) :=
  let m := headPrice p a b i R
  let h := fixedCost p 1
  (m+h+h)+(m+keyPrice p i R+h)+(m+h+h)

def tapPrice (p : Profile) (a : Unary W) (b : Unary U) (i R : ℕ) :=
  prefixPrice p a i R + fixedCost p (fieldWidth p) + skipPrice p b i R +
    fixedCost p 1 + fixedCost p 1

def rowPrice (p : Profile) (a : Unary W) (b : Unary U) (i R : ℕ) :=
  let m := loadPrice p a b i R
  let h := fixedCost p 2
  m+h+(fieldWidth p * tapPrice p a b i R + fixedCost p 0)+h+m

def bankPrice (p : Profile) (a : Unary W) (b : Unary U) (i R : ℕ) :=
  loopCap b 1 i R (rowPrice p a b i (Layer.frame b 1 i R))

theorem load_cost (a : Unary W) (b : Unary U) (i R : ℕ) :
    (loadKey (C:=C) (d:=d) (Γ:=Γ) p a b).meter i R ≤ loadPrice p a b i R := by
  have m : (headMove (C:=C) (d:=d) (Γ:=Γ) p a b).meter i R ≤ headPrice p a b i R :=
    combine (prefix_cost (p:=p) (U:=U) (C:=C) (d:=d+2) (Γ:=scope Γ U) a i R)
      (times_cost (p:=p) b (fieldWidth p) i R)
  have f (op : Tag) :=
    (Layer.fixed_meter (u:=U) (c:=C) (d:=d+2) (Γ:=scope Γ U) (p:=p) [literal op] i R).le
  have x := combine (combine m (f .flip)) (f .reset)
  have k := combine (combine m (key_cost (p:=p) i R)) (f .reset)
  exact combine (combine x k) x

theorem read_cost (a : Unary W) (b : Unary U) (xs : List (Fin (fieldWidth p))) (i R : ℕ) :
    (readSlice (C:=C) (d:=d) (Γ:=Γ) a b xs).meter i R ≤
      xs.length * tapPrice p a b i R + fixedCost p 0 := by
  have f (ts : List (Token p)) :=
    (Layer.fixed_meter (u:=U) (c:=C) (d:=d+2) (Γ:=scope Γ U) ts i R).le
  induction xs with
  | nil => rw [List.length_nil,zero_mul,zero_add]; exact f []
  | cons j xs ih =>
    have h : fixedCost p (units p j.val).length ≤ fixedCost p (fieldWidth p) := by
      rw [units,List.length_replicate]
      have le := j.isLt.le
      unfold fixedCost;gcongr
    have m : (tapMove (C:=C) (d:=d) (Γ:=Γ) a b j).meter i R ≤
        prefixPrice p a i R + fixedCost p (fieldWidth p) + skipPrice p b i R :=
      combine (combine (prefix_cost (p:=p) a i R) ((f _).trans h)) (skip_cost (p:=p) b i R)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (tapPrice _ _ _ _ _),Nat.add_assoc]
    exact combine (combine (combine m (f [tapToken p j])) (f [literal .reset])) ih

theorem row_cost (a : Unary W) (b : Unary U) (i R : ℕ) :
    (row (C:=C) (d:=d) (Γ:=Γ) p a b).meter i R ≤ rowPrice p a b i R := by
  have m := load_cost (C:=C) (d:=d) (Γ:=Γ) (p:=p) a b i R
  have h := (Layer.fixed_meter (u:=U) (c:=C) (d:=d+2) (Γ:=scope Γ U) (p:=p)
    [literal .hash,literal .reset] i R).le
  have l := read_cost (C:=C) (d:=d) (Γ:=Γ) (p:=p) a b (List.finRange _).reverse i R
  rw [List.length_reverse,List.length_finRange] at l
  exact combine (combine (combine (combine m h) l) h) m

theorem bank_cost (a : Unary W) (b : Unary U) (i R : ℕ) :
    (bank (C:=C) (d:=d) (Γ:=Γ) p a b).meter i R ≤ bankPrice p a b i R :=
  Layer.loop_meter (d:=d) (Γ:=Γ) b 1 (row (C:=C) p a b) i R _ (row_cost a b i _)

end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print
