import MatDiscrete
import MatFull
import MatHeaderMonitor

/-! Finite-alphabet obligations. For fixed public dimensions we can
generate the resulting tape by a finite input table. A generator for
varying sizes must also meet the uniformity requirement. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w : ℕ}
open Source PrivateCoins Assembly RewindAmplify QuantumChallengeCell
open Wire
variable {X : Type} [LinearOrder (Derive p)]

theorem header_corresponds (u c w : ℕ) [NeZero u] [NeZero c]
    (src : List (Opcode p)) (hs : Physical.HeaderGate.Supported src)
    (base : X → Ietf.Primitives) (n : ℕ) :
    Corresponds (Physical.Printer.family p (fun _ => u) w src)
      (Schedule.lift (Physical.HeaderGate.schedule u c w src hs)) base n :=
  of_uniform _ _ _ _ (Physical.HeaderGate.corresponds u c w src hs base n)

abbrev rest (p : Profile) (w q : ℕ) :=
  let n := slots p + width p w q + 1
  n+1+(n+2)

variable {users caps work : ℕ → ℕ} (f : Source.Family p users work)
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]

def blocksAt (z : Packet p (users n) cap) :
    Circuit.Listing p (rest p (work n) (f.uniform.time n)+1) (probes f n) :=
  Circuit.listing (w:=width p (work n) (f.uniform.time n)) (index p)
    (controllers f n cap z.1 z.2)

abbrev Compiler (p : Profile) (u c w q : ℕ) :=
  Packet p u c → Circuit.Synthesis p (rest p w q + 1)

def printed (r : Compiler p (users n) cap (work n) (f.uniform.time n))
    (z : Packet p (users n) cap) :=
  Circuit.words (n:=rest p (work n) (f.uniform.time n)) (r z) (blocksAt f n cap z)

/-- Transport the layout before instantiating the source plan. -/
private theorem replace_script {d q : ℕ} {I J M : Type} [Fintype I] {wt : I → ℕ}
    {B : ℕ} {h : Tape p} {T : Table p} {m : J → M} {P : Public.Plan I J M}
    (r : Circuit.Synthesis p (d+1)) (L : Circuit.Listing p (d+1) q)
    (ok : Circuit.Exact r L)
    (parts : ∃ l : Layout wt B (Register p (d+1)),
      BasisParts l h T m P (Circuit.expand L).script) :
    ∃ l : Layout wt B (Register p (d+1)),
      BasisParts l h T m P (parse d (Circuit.words r L)) := by
  obtain ⟨l, e⟩ := parts
  exact ⟨l, Circuit.parse_ok r L ok e⟩

section
open SparseDB GHS5 QuantumDecapInstrument.Sequence
variable {D M S R C Z : Type}
  [Fintype Z] [Fintype R] [Nonempty R] [Fintype M] [Nonempty M]
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)] [Fintype C]
attribute [local instance 2000] Classical.typeDecidableEq

variable (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (a : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired a) {q d : ℕ} (cap : Bounded a Finset.univ q q d)
    (s : (GHS5.Slot u c) → S) (aux : Exchange.Coins (GHS5.Slot u c) D M S C) (body : (GHS5.Slot u c) → C)
    (h : PrivateCoins.Tape p) (T : Table p) (m : (GHS5.Slot u c) → M)


private theorem map_columns {K : Type} [Fintype K] {a₁ a₂ : Script p K}
    (ha : Columns pk fb enc pad a ψ unit paired cap s aux body h T m a₁)
    (step : ∀ {I J M : Type} [Fintype I] {wt : I → ℕ}
      {B : ℕ} {h : Tape p} {T : Table p} {m : J → M} {P : Public.Plan I J M},
      (∃ l : Layout wt B K, BasisParts l h T m P a₁) →
      ∃ l : Layout wt B K, BasisParts l h T m P a₂) :
    Columns pk fb enc pad a ψ unit paired cap s aux body h T m a₂ :=
  step ha

end

private theorem transport {d : ℕ} [NeZero u] [NeZero c] {W : Type} [Fintype W]
    {a b : PublicData p u c → Script p (Register p d)}
    {base : Ietf.Primitives} {A : Table p → Parallel.Strategy p W 1 u}
    {D Q k : ℕ} {fit : ∀ T pk, Parallel.Fits ((A T).play pk) D Q k}
    (ha : Refines a base A D Q k fit)
    (step : ∀ z {I J M : Type} [Fintype I] {wt : I → ℕ}
      {B : ℕ} {h : Tape p} {T : Table p} {m : J → M} {P : Public.Plan I J M},
      (∃ l : Layout wt B (Register p d), BasisParts l h T m P (a z)) →
      ∃ l : Layout wt B (Register p d), BasisParts l h T m P (b z)) :
    Refines b base A D Q k fit := by
  intro v s aux body m
  exact map_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ha v s aux body m) (step _)

theorem corresponds_of_synthesis [NeZero (caps n)]
    (b : Schedule p users caps (fun j => rest p (work j) (f.uniform.time j)))
    (base : X → Ietf.Primitives)
    (r : Compiler p (users n) (caps n) (work n) (f.uniform.time n))
    (synth : ∀ z, Circuit.Exact (r z) (blocksAt f n (caps n) z))
    (printer : ∀ z, b.words n z = printed f n (caps n) r z) :
    Corresponds f b base n := by
  intro x
  refine transport (full_refines f n (caps n) (base x)) ?_
  intro z I J M inst wt B h T m P
  rw [full_registered,Schedule.build_eq,printer]
  let y : Packet p (users n) (caps n) := (z, registered (ofBase p (base x)) z.keys)
  exact replace_script (r y) (blocksAt f n (caps n) y) (synth y)

def tabulate (out : Packet p u c → List (Token p)) (d : ℕ) :
    Schedule p (fun _ => u) (fun _ => c) (fun _ => d) :=
  letI := Physical.finite_public p u c
  { readCache := true
    words := fun _ => out
    uniform := Physical.Printer.byInput (serial true) out (serial_exact true) serial_injective
    widthGen := Physical.Printer.fixed (List.replicate d true) _
    boundGen := Physical.Printer.byInputBound (serial true) out (serial_exact true) serial_injective }

variable [NeZero u] [NeZero c]

theorem fixed_of_synthesis (src : List (Opcode p)) (base : X → Ietf.Primitives)
    (r : Compiler p u c w (src.length+1))
    (synth : ∀ z, Circuit.Exact (r z)
      (blocksAt (Physical.Printer.family p (fun _ => u) w src) 0 c z)) (j : ℕ) :
    Corresponds (Physical.Printer.family p (fun _ => u) w src)
      (tabulate (printed (Physical.Printer.family p (fun _ => u) w src) 0 c r)
        (rest p w (src.length+1))) base j :=
  corresponds_of_synthesis (caps:=fun _ => c)
    (Physical.Printer.family p (fun _ => u) w src) j _ base r synth (fun _ => rfl)

end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
