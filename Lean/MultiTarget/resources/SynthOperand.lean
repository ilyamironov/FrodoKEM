import SynthReaderSelect
import CoherentBus
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n k q m t : ℕ}

open Source.Adaptive.Readout
open QuantumChallengeCell Control.Structural QuantumSparseStorage.SlotGates
open Wire Hardware QuantumSparseStorage.Reversible
open Structural.Control StructPort.Route
open Source.Adaptive.Readout.Packed
open Tick (gates controller controller_cost)
open Tick.Sweep (board wires)
namespace Selector

section
variable {I O A : Type} (a : Wiring I O A n)

def install (p : Profile) (x : I → Bool) (v : O → Bool) : Register p n :=
  store a.dst (store a.src (initial p n) x) v

theorem install_src (p : Profile) (x : I → Bool) (v : O → Bool) :
    (install a p x v).2 ∘ a.src = x :=
  (read_away _ _ a.apart _ _).trans (funext (here a.src _ x))

theorem install_clean (p : Profile) (x : I → Bool) (v : O → Bool) (j : A) :
    (install a p x v).2 (a.tmp j) = false := by
  rw [install,other _ _ _ _ (fun i => a.far i j),other _ _ _ _ (fun i => a.away i j)]
  rfl

theorem install_shift (p : Profile) (x : I → Bool) (v r : O → Bool) :
    Hardware.add a.dst (install a p x v) r = install a p x (fun i => v i ^^ r i) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases hit : ∃ i, a.dst i = j
  · obtain ⟨i,rfl⟩ := hit
    simp only [Hardware.add,install,here]
  · have miss := not_exists.mp hit
    simp only [Hardware.add,install,other _ _ _ _ miss]
end

open Coherent
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _

theorem mux_along {J O : Type} [Fintype J] [Fintype O]
    (src : J → Coherent.Word O → Register p n) (f : J → Coherent.Word O)
    (h : Tape p) (T : Table p) (gs : List (Op p n))
    (pull : ∀ y v,
      Fetch.Pull h T gs (src y v) (src y (fun i => v i ^^ f y i)) ∧
      Fetch.Pull h T (daggerBlock gs) (src y (fun i => v i ^^ f y i)) (src y v)) :
    let e := fun x : Coherent.Word O × J => (x.2,src x.2 x.1)
    Physical.HeaderGate.Along e (Coherent.load f) (act fun _ => Assembly.gate h T (block gs)) ∧
    Physical.HeaderGate.Along e (Coherent.load f).symm (act fun _ => Assembly.gate h T (block (daggerBlock gs))) := by
  intro e
  constructor
  · intro s t agree
    rintro ⟨v,y⟩
    let v' : Coherent.Word O := fun i => v i ^^ f y i
    have step := (pull y v').1 (WithLp.toLp 2 fun i => t (y,i))
    rw [show (fun i => v' i ^^ f y i) = v by funext i; simp [v']] at step
    exact step.trans (agree (v',y))
  · intro s t agree
    rintro ⟨v,y⟩
    rw [Coherent.load,LinearIsometryEquiv.piLpCongrLeft_symm]
    have step := (pull y v).2 (WithLp.toLp 2 fun i => t (y,i))
    exact step.trans (agree ((fun i => v i ^^ f y i),y))

variable [NeZero u] (w n q k l : ℕ) (le : n ≤ 2*q) (z : Packet p u c)
  (ops : List (Source.Opcode p)) (fit : ops.length ≤ q)
  (a : Phase q) (j : Fin (4*q))
local notation "F" => Coherent.Word (Pins.Code p w u q)
local notation "J" => QROM.Word (rowBits p) × Pins.Bus p w q k l
local notation "W" => board (Packed.rows z) (Physical.emptyEntry p w) n ops fit (pass a) j.val
local notation "R" => Register p (wires p w u c q n)
local notation "f" => Pins.instruction w q k l le z ops (pass a) j.val

def join (x : F × J) : J × R :=
  (x.2,install W p (Pins.signals w q k l le x.2.2) x.1)

local notation "E" => join w n q k l le z ops fit a j

theorem join_inj : Function.Injective E := by
  rintro ⟨v,x⟩ ⟨r,y⟩ e
  have eq : x = y := congrArg Prod.fst e
  subst y
  refine Prod.ext (funext fun i => ?_) rfl
  have atBit := congrArg (fun v : J × R => v.2.2 ((W).dst i)) e
  simpa only [join,install,here] using atBit

theorem installed {N : ℕ} (h : Tape p) (T : Table p)
    (board' : Tick.Placement (Packed.rows z) (Physical.emptyEntry p w) n (4*q) (pass a) j.val ops N) (y : J) (v : F) :
    let gs := Tick.gates (Packed.rows z) (Physical.emptyEntry p w) n (4*q) (pass a) j.val ops board'
    let src := install board' p (Pins.signals w q k l le y.2)
    let v' : F := fun i => v i ^^ f y.2 i
    Fetch.Pull h T gs (src v) (src v') ∧
      Fetch.Pull h T (daggerBlock gs) (src v') (src v) := by
  intro gs src v'
  have step := Pins.physical w q k l le z ops (pass a) j.val board' h T (src v) y.2
    (install_clean board' _ _ _) (install_src board' _ _ _)
  unfold src at step
  rw [install_shift] at step
  exact step

/-- Both programs returned by the indexed parser implement the two
directions of the payload XOR on the same layout, for arbitrary input
amplitudes and dirty payloads. The row buffer remains a spectator. -/
theorem selector_pair (h : Tape p) (T : Table p) :
    ∃ g r, fetchPair w n z ops fit a j = some (g,r) ∧
      Physical.HeaderGate.Along E (Coherent.load (fun x : J => f x.2)) (act fun _ => Assembly.gate h T g) ∧
      Physical.HeaderGate.Along E (Coherent.load (fun x : J => f x.2)).symm (act fun _ => Assembly.gate h T r) := by
  let src (y : J) (v : F) := install W p (Pins.signals w q k l le y.2) v
  have emitted := pair_correct w n z ops fit a j
  refine ⟨_,_,emitted,?_⟩
  refine mux_along src (fun y : J => f y.2) h T (forward w n z ops fit (pass a) j.val) ?_
  exact installed w n q k l le z ops a j h T W

end Selector
end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
