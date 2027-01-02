import DirectCycles
import DirectRefines
import DirectPrinterLayout

/-! Equality of the unrolled machine output and the structural assembler.
The proof compares the actual wire numbers, including each fresh bit. -/
namespace Frodo.Security.SeedOnly.UniformGate.Direct
open QuantumPuncture Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 400

open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture.Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source Source.Translate PrivateCoins Assembly
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w d k n q : ℕ}

open Physical
namespace Series

theorem pushed (p : Profile) (w k : ℕ) (a : Kind) :
    Suffix.push p k (a.command w) =
      a.target p (data p k (0 : Fin (w+1))) := by cases a <;> rfl

theorem work_emit (p : Profile) (s : List Kind) (a : Flow w)
    (f : Fin (prependWork s a).count → Fin k)
    (l : Fin a.count → Fin k)
    (eq : ∀ i j, i.val = j.val → f i = l j) :
    Flow.emit p k (prependWork s a) f =
      s.map (Kind.target p (data p k (0 : Fin (w+1)))) ++ Flow.emit p k a l := by
  induction s with
  | nil =>
    have h : f = l := funext fun i => eq i i rfl
    rw [h]; rfl
  | cons j xs ih =>
    change Suffix.push p k (j.command w) :: Flow.emit p k (prependWork xs a) f = _
    rw [List.map_cons,List.cons_append,pushed]
    exact congrArg (List.cons _) (ih _ eq)

def group (p : Profile) (w : ℕ) (s : List Kind) (j : Fin k) : List (Op p (Translate.width p w+k)) :=
  s.map (Kind.target p (data p k (0 : Fin (w+1)))) ++
    [.localGate (readGate p (0 : Fin (w+1)) j)] ++
    (feed p (0 : Fin (w+1)) j .had).map Op.localGate

theorem cycles_emit (p : Profile) (w : ℕ) (s : List Kind) (m : ℕ)
    (f : Fin (cycles w s m).count → Fin k) (l : Fin m → Fin k)
    (eq : ∀ i j, i.val = j.val → f i = l j) :
    Flow.emit p k (cycles w s m) f =
      (List.ofFn (fun j => group p w s (l j))).flatten := by
  induction m with
  | zero => rw [List.ofFn_zero,List.flatten_nil]; rfl
  | succ m ih =>
    let a := cycles w s m
    let h : Fin a.count → Fin k := fun i => l (Fin.cast (cycles_count w s m) i).succ
    let r : Fin (a.count+1) → Fin k := Fin.cons (l 0) h
    change Flow.emit p k (prependWork s (.observe 0 .had a)) f = _
    rw [work_emit p s (.observe 0 .had a) f r ?_,Flow.emit_observe p k 0 .had a r,List.ofFn_succ,List.flatten_cons]
    · have e : (fun j : Fin a.count => r j.succ) = h := by funext j; simp [r]
      rw [e,ih h (fun j => l j.succ) (by
        intro i j he
        exact congrArg l (Fin.ext (congrArg Nat.succ he)))]
      simp [group,r,List.append_assoc]
    · intro i j he
      cases j using Fin.cases with
      | zero => exact eq i 0 he
      | succ j =>
        rw [show r j.succ = h j by simp [r]]
        exact eq i _ he

def listingAt (p : Profile) (w q m : ℕ) (s : List Kind) :
    Assembler.Listing p (Board.wires p w m q) where
  boot := (List.ofFn (fun i : Fin m =>
    group p w s (Fin.castAdd (1+Board.room p w m q+1) i))).flatten
  probes := List.replicate q ⟨[],[],[],Fin.last _⟩
  tail := []
  signal := data p (m+(1+Board.room p w m q)+1) 0

theorem assembled (p : Profile) (w q m : ℕ) (s : List Kind) (a : Flow w)
    (cnt : a.count = m) (out : a.output = 0)
    (ok : ∀ {k} (f : Fin a.count → Fin k) (l : Fin m → Fin k),
      (∀ i j, i.val = j.val → f i = l j) →
      Flow.emit p k a f = (List.ofFn (fun j => group p w s (l j))).flatten) :
    encode p q a = Assembler.emit (listingAt p w (q+q) m s) := by
  subst m
  unfold encode Board.listing listingAt
  rw [out]
  erw [ok (k:=a.count+(1+Board.room p w a.count (q+q))+1)
    (Fin.castAdd (1+Board.room p w a.count (q+q)+1)) (Fin.castAdd (1+Board.room p w a.count (q+q)+1))
    (by intro i j h; exact congrArg _ (Fin.ext h))]

theorem encode_eq (p : Profile) (s : List Kind) (n : ℕ) :
    encode p (g s n) (cycles n s n) = Assembler.emit (listing p s n) :=
  assembled p n (g s n) n s _ (cycles_count n s n) (cycles_output n s n)
    (fun f => cycles_emit p n s n f)

end Series
end
end Frodo.Security.SeedOnly.UniformGate.Direct
