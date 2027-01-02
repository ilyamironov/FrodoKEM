import MatProject
import MatRowAddress
import PhysSetup

/-! A common reversible assembly for every measured source. A public
matrix is supplied for each key. Bootstrap queries fill the other two
banks. No setup identifier or challenge bit is a compiler argument.

The target here is Assembly.Script. Its fixed blocks are unitaries on
the stated register, with no claim of elementary gate synthesis. -/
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
open Wire Games QuantumDecapInstrument.Sequence SparseDB
open private Wire.emit_fits from QueryCount

variable [LinearOrder (Derive p)]
variable {users work : ℕ → ℕ} (f : Source.Family p users work)
    (n : ℕ) [NeZero (users n)] (cap : ℕ) [NeZero cap]


/-- A conditional block bank indexed by the two oracle responses. -/
def localRun (z : (Wire.PublicData p (users n) cap)) (enc : Field p → Field p → Seed p → Body p)
    (g : G₁ p) (aux : Shared.Coins p (users n) cap) (T : Table p) :
    LocalPlan (Data p (work n) (f.uniform.time n)) ((f.uniform.time n)+(f.uniform.time n)) :=
  let a := (f.strategy n T).play z.keys
  let h : History p (users n) cap := Hist.empty
  blocks (g ∘ z.keys) z.fallback enc (Wire.emit g (Parallel.compile a) h)
    ((f.strategy n T).initial z.keys) ((f.strategy n T).unit z.keys) (parallel_paired g a h)
    (Wire.emit_fits g a (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n T z.keys) h Finset.univ
      (fun _ _ _ => Finset.mem_univ _)) z.salt aux z.body z.candidate
    ((Physical.scheduled_height (f.scheduled n T z.keys) g h).trans
      (Nat.mul_le_mul_left _ (f.uniform.length n z.keys)))

def reencrypt (A : Fin u → Matrix p) (keys : Fin u → Pub p) [NeZero u]
    (g : G₁ p) (T : Table p) (digest : Field p) :=
  let i := Wire.digestOwner p (g ∘ keys) digest
  encrypt (A i) T (keys i)

theorem reencrypt_eq [NeZero u] (base : Ietf.Primitives) (keys : Fin u → Pub p)
    (g : G₁ p) (T : Table p) :
    reencrypt (registered (ofBase p base) keys) keys g T =
    fun d => (pke p (primitives p base T)).encrypt (keys (Wire.digestOwner p (g ∘ keys) d)) := by
  funext d
  exact encrypt_ofBase T _ base

def controllers (z : (Wire.PublicData p (users n) cap)) (A : Fin (users n) → Matrix p) (d : Loader.Mem p) :
    LocalPlan (Data p (work n) (f.uniform.time n)) ((f.uniform.time n)+(f.uniform.time n)) :=
  let env := Loader.unpack p d
  let rs := splitTape p env.1
  localRun f n cap z (reencrypt A z.keys rs.1 env.2) rs.1
    (rs.2.1,rs.2.2,z.pads) env.2

variable {K : Type} [Fintype K]

def generate (b : Target p (work n) (f.uniform.time n) K)
    (A : Oracle p) (z : Wire.PublicData p (users n) cap) : Script p K :=
  b.make (controllers f n cap z ((Port.fill A z.keys).perm (Port.blank p,empty p (users n))).2)

theorem generate_refines (b : Target p (work n) (f.uniform.time n) K) (base : Ietf.Primitives) :
    Refines (generate f n cap b (ofBase p base)) base (f.strategy n)
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) := by
  intro v s aux body m
  let keys := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let g := (v (0,0)).2.2.1
  let z : (Wire.PublicData p (users n) cap) := ⟨keys,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩
  let h : History p (users n) cap := Hist.empty
  let ht := (Physical.scheduled_height (f.scheduled n T keys) g h).trans
    (Nat.mul_le_mul_left _ (f.uniform.length n keys))
  dsimp only
  unfold generate
  rw [Port.fill_clean]
  refine realizes _ _ _ _ _ _ _ _ _ _ _ _ ht b _ _
    (controllers f n cap z (registered (ofBase p base) keys)) ?_
  unfold controllers
  rw [Loader.unpack_loaded]
  dsimp only
  rw [Equiv.apply_symm_apply]
  unfold z
  dsimp only
  rw [reencrypt_eq]
  rfl

def build (A : Oracle p) :=
  generate f n cap (bankTarget p (work n) (f.uniform.time n)) A

theorem assembled_refines (base : Ietf.Primitives) :
    Refines (build f n cap (ofBase p base)) base (f.strategy n)
      (f.uniform.time n) (f.uniform.time n) (f.uniform.time n) (f.fit n) :=
  generate_refines f n cap (bankTarget p (work n) (f.uniform.time n)) base

theorem same_readout (base : Ietf.Primitives)
    (v : GHS5.Slot (users n) cap → Rich p)
    (s : GHS5.Slot (users n) cap → Salt p) (aux : Shared.Coins p (users n) cap)
    (body : GHS5.Slot (users n) cap → Body p) (m : GHS5.Slot (users n) cap → Field p) :
    measureScript ((splitTape p).symm ((v (0,0)).2.2.1,aux.1,aux.2.1)) (v (0,0)).2.1
      (build f n cap (ofBase p base)
        ⟨fun i => (v (i,0)).1,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩) =
    UniformGate.decision base (f.strategy n) cap v s aux body :=
  (assembled_refines f n cap base).forward_eq v s aux body m
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle
