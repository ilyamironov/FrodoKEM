import AddressFragment
import AddressFrame
import AddressWireAdjoint
import SynthTransportScript
import AddressListing
import WidePortPins
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open WidePort.Switch (Lane)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w q : ℕ}

open Physical.HeaderGate (Along)
variable {I : Type} [Fintype I]
open Binary (Listing Probe)
open SynthTransport (Rel CellAlong)

def signal (p : Profile) (i : Fin (w+1)) :=
  Finset.univ.filter (fun x : Space p (w+1) => x.2.2 i = true)

abbrev Mode (p : Profile) (w : ℕ) :=
  List (Instr p (w+1)) → Program p (Space p (w+1))

def seeded (c : Coins p q) : Mode p w := fun xs => .block (compile c xs)

def interpret (f : Mode p w) (l : Listing p w) : Script p (Space p (w+1)) :=
  ⟨(empty p,initial p _),f l.boot,l.probes.map (fun c =>
    ⟨f c.before,f c.test,f c.oracle,signal p l.signal⟩), f l.tail,signal p l.signal⟩

def decoded (f : Mode p w) (raw : List Bool) :=
  interpret f ((Binary.read p w raw).getD ⟨[],[],[],0⟩)

@[simp] theorem decoded_emit (f : Mode p w) (l : Listing p w) :
    decoded f (Binary.emit l) = interpret f l := by simp [decoded]

variable (e : I → Space p (w+1))

structure Stage (c : Cell p I) where
  before : Fragment e c.before
  test : Fragment e c.test
  oracle : Fragment e c.oracle

inductive Steps : List (Cell p I) → Type 1
  | nil : Steps []
  | cons {c cs} : Stage e c → Steps cs → Steps (c :: cs)

structure Synthesis (s : Script p I) where
  start : Fragment e s.boot
  steps : Steps e s.cells
  finish : Fragment e s.decide

variable {e} {s : Script p I}

def Steps.list : {cs : List (Cell p I)} → Steps e cs → List (Probe p w)
  | _, .nil => []
  | _, .cons a rest => ⟨a.before.code,a.test.code,a.oracle.code⟩ :: rest.list

@[simp] theorem Steps.length {cs : List (Cell p I)} (x : Steps e cs) :
    x.list.length = cs.length := by
  induction x <;> simp_all [list]

def Synthesis.listing (x : Synthesis e s) (j : Fin (w+1)) : Listing p w :=
  ⟨x.start.code,x.steps.list,x.finish.code,j⟩

theorem Steps.ok {cs : List (Cell p I)} (x : Steps e cs)
    (h : Tape p) (T : Table p) (f : Mode p w)
    (sim : ∀ {a} (y : Fragment e a), Along e (gate h T a) (gate h T (f y.code)))
    (j : Fin (w+1)) (ready : ∀ c ∈ cs, ∀ i, (e i).2.2 j = true ↔ i ∈ c.ready) :
    List.Forall₂ (CellAlong h T e) cs (x.list.map fun c =>
      ⟨f c.before,f c.test,f c.oracle,signal p j⟩) := by
  induction x with
  | nil => exact .nil
  | @cons c cs a rest ih =>
    refine .cons ⟨sim a.before,sim a.test,sim a.oracle,?_⟩
      (ih (fun b hb => ready b (List.mem_cons_of_mem _ hb)))
    intro i
    simp only [signal,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ready c (by simp) i

/-- Transfer the complete parsed listing, using a single common signal.
The two instances below differ only in how each instruction runs. -/
theorem Synthesis.ok (x : Synthesis e s) (h : Tape p) (T : Table p) (f : Mode p w)
    (sim : ∀ {a} (y : Fragment e a), Along e (gate h T a) (gate h T (f y.code)))
    (j : Fin (w+1)) (start : (empty p,initial p _) = e s.initial)
    (event : ∀ i, (e i).2.2 j = true ↔ i ∈ s.event)
    (ready : ∀ c ∈ s.cells, ∀ i, (e i).2.2 j = true ↔ i ∈ c.ready) :
    Rel h T e s (decoded f (Binary.emit (x.listing j))) := by
  rw [decoded_emit]
  refine ⟨start,sim x.start,x.steps.ok h T f sim j ready,sim x.finish,?_⟩
  intro i
  change e i ∈ signal p j ↔ i ∈ s.event
  simp only [signal,Finset.mem_filter,Finset.mem_univ,true_and]
  exact event i

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire
