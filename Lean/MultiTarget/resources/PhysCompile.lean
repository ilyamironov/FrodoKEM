import PhysDecode
import PhysColumnsProof
import PhysPrinter
import UniformCCA

/-! # Physical compilation of decoded oracle circuits

The source decoder returns an error on instructions outside its language.
The emitted stream is independent of the hidden primitives, the completion
of the public keys, and the implementation of the shared oracle. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open Wire Games SparseDB QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)]

def wires (p : Profile) (w g : ℕ) := size p w (addressWidth p) (g+g) 0

def assemble (p : Profile) (g : ℕ) (out : List (Translate.Command w) × Fin (w+1)) :=
  Assembler.emit (listing p (addressWidth p) (g+g) 0 out.1 out.2)

def compile (w g : ℕ) (src : List (Opcode p)) : Option (List (Token p)) :=
  (Translate.decode src (start p w 1)).map (assemble p g)

section
variable [NeZero u] [NeZero c] (code : (Fin u → Pub p) → List (Opcode p))
  (g : ℕ) (base : Ietf.Primitives)
  (fit : ∀ T pk, Parallel.Fits ((Source.strategy p w u T code).play pk) g g g)
  (words : PublicData p u c → List (Token p))

theorem refines
    (ok : ∀ z, ∃ ys i, Translate.decode (code z.keys) (start p w u) = some (ys,i) ∧
        words z = assemble p g (ys,i)) :
    Refines (fun z => parse (wires p w g) (words z)) base
      (fun T => Source.strategy p w u T code) g g g fit := by
  intro v s aux body m
  let pubs := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let dg := (v (0,0)).2.2.1
  let z : PublicData p u c := ⟨pubs,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩
  obtain ⟨ys,i,dec,emit⟩ := ok z
  have play : (Source.strategy p w u T code).play pubs = Translate.transcript T i ys :=
    (Translate.decode_ok T _ _ _ _ dec).1
  dsimp only
  rewrite [emit]
  exact transcript_columns (canonical p) 0 T i ys dg Hist.empty _ _ _ _ _ play _ _ _ s aux body _ m

theorem compiled_refines (ok : ∀ z, compile w g (code z.keys) = some (words z)) :
    Refines (fun z => parse (wires p w g) (words z)) base
      (fun T => Source.strategy p w u T code) g g g fit := by
  apply refines
  intro z
  have dec := ok z
  unfold compile at dec
  rw [Option.map_eq_some_iff] at dec
  obtain ⟨⟨ys,i⟩,success,out⟩ := dec
  exact ⟨ys,i,(decode_users _ _ _).trans success,out.symm⟩

end

variable {users caps work : ℕ → ℕ} {X : Type}

/-- A stream equality suffices even when the source code depends on public keys. -/
theorem corresponds_of_words (f : Family p users work)
    (b : Schedule p users caps (fun n => wires p (work n) (f.uniform.time n)))
    (base : X → Ietf.Primitives) (n : ℕ) [NeZero (users n)] [NeZero (caps n)]
    (emit : ∀ z, compile (work n) (f.uniform.time n) (f.code n z.keys) = some (b.words n z)) :
    Corresponds f b base n :=
  fun x => compiled_refines (f.code n) (f.uniform.time n) (base x) (f.fit n) (b.words n) emit

/-- Generate both machines, including the unary width and clock printers.
The number of public users and challenges may vary with the input size. -/
def monitor (p : Profile) (users caps : ℕ → ℕ) (w : ℕ) (src : List (Opcode p)) :=
  (compile w (src.length+1) src).map
    (Printer.schedule p users caps (wires p w (src.length+1)))

theorem corresponds (src : List (Opcode p)) (base : X → Ietf.Primitives)
    (n : ℕ) [NeZero (users n)] [NeZero (caps n)]
    {b : Schedule p users caps (fun _ => wires p w (src.length+1))}
    (ok : monitor p users caps w src = some b) :
    Corresponds (Printer.family p users w src) b base n := by
  unfold monitor at ok
  rw [Option.map_eq_some_iff] at ok
  obtain ⟨stream,e,rfl⟩ := ok
  exact corresponds_of_words (Printer.family p users w src)
    (Printer.schedule p users caps (wires p w (src.length+1)) stream) base n (fun _ => e)
end
end Frodo.Security.SeedOnly.UniformGate.Physical
