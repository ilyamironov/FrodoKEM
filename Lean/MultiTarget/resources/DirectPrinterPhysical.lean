import DirectPrinterDemo

/-! Elementary operations priced from the actual token reader. In
particular, empty padding still executes test, uncomputation and flag
gates. The reflection depends on the concrete initial register. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

namespace Assembler
open private read_ins read_segments addAll state from QAssembler

variable {p : Profile} {w : ℕ}

def Listing.passGates (L : Listing p w) (q : ℕ) :=
  blockPhysical q L.boot +
    2*((L.probes.map (Segment.physical q)).sum + blockPhysical q L.tail) +
    (2*L.probes.length+1)*3 + 4 + 2

private theorem saved_gates (q : ℕ) (a : Segment p (w+1)) :
    (saved a).physical q = a.physical q := by
  simp [saved,Segment.physical,blockPhysical]

theorem pass_emit (q : ℕ) (L : Listing p w) :
    ((emit L).foldl Reader.step ({} : Reader p w)).physical q = L.passGates q := by
  simp only [emit,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [read_ins _ L.boot rfl]
  have boot : addAll (Reader.step ({} : Reader p w) (literal .boot)) L.boot =
      state L.boot.reverse [] 0 0 := by simp [addAll,Reader.step,literal,state]
  rw [boot,read_segments,read_ins _ L.tail rfl,read_move]
  simp [Reader.physical,addAll,state,Listing.passGates,blockPhysical,List.map_map,
    Function.comp_def,saved_gates,write_count,phaseSequence]

theorem physical_emit (t q j : ℕ) (L : Listing p w) :
    physical w t q j (emit L) =
      (2*j+1)*L.passGates q + j*(6+reflectionCost _ (binary p (w+1) (initial p (w+1)))) := by
  exact congrArg (fun a => (2*j+1)*a + j*(6+reflectionCost _ (binary p (w+1) (initial p (w+1)))))
    (pass_emit q L)

end Assembler

namespace Direct.Series

variable (p : Profile) (s : List Kind) (n q : ℕ)

theorem part_gates (k : Fin n) :
    ((part p s n k).map (Op.physical q)).sum = s.length+16 := by
  have h : Op.physical q ∘ Kind.target p (i p s n) = fun _ => 1 := by
    funext a; cases a <;> rfl
  rw [part,List.map_append,List.map_append,List.map_map,h,List.sum_append,List.sum_append]
  have first (l : List Kind) : (l.map (fun _ => 1 : Kind → ℕ)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
  rw [first]
  simp only [Structural.Control.controlledH,Structural.Control.turn,Structural.Control.undo,
    Local.dagger,List.reverse_cons,List.reverse_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,Op.physical,Local.gates,List.sum_cons,List.sum_nil]
  omega

theorem boot_gates :
    blockPhysical q (listing p s n).boot = n*(s.length+16)+1 := by
  simp only [blockPhysical,listing,List.map_flatten,List.sum_flatten,List.map_ofFn,
    Function.comp_def,part_gates,List.ofFn_const,List.sum_replicate,Nat.nsmul_eq_mul]

theorem pass_gates :
    (listing p s n).passGates q = n*(s.length+16) + 28*g s n + 12 := by
  rw [Assembler.Listing.passGates,boot_gates]
  have pad : (⟨[],[],[],Fin.last (last p s n)⟩ : Segment p (last p s n+1)).physical q = 4 := rfl
  have tail : blockPhysical q (p:=p) (w:=last p s n+1) [] = 1 := rfl
  simp only [listing,List.map_replicate,List.sum_replicate,Nat.nsmul_eq_mul,pad,tail,
    List.length_replicate]
  ring

variable {u c : ℕ → ℕ} (sz : Sizes u c)

theorem actualTime (l j : ℕ) (A : MatrixOracle.Oracle p) (z : Wire.PublicData p (u n) (c n)) :
    let b := schedule p s sz
    let w := last p s n
    let t := probes (source p u s) n
    b.runTime t n l j A z = b.startup n l + rate p t w +
      ((2*j+1)*(n*(s.length+16) + 28*g s n + 12) +
        j*(6+reflectionCost _ (binary p (w+1) (initial p (w+1))))) := by
  dsimp only
  rw [MatrixOracle.Schedule.runTime_eq, MatrixOracle.Schedule.elapsed, emitted,
    Assembler.physical_emit,pass_gates]

end Direct.Series
end
end Frodo.Security.SeedOnly.UniformGate
