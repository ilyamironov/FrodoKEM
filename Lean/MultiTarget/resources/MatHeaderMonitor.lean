import MatHeaderRealize
import PhysMonitor

/-! Compile each supported source to actual monitor tokens. The printer
reads only public information. The uniform family bound below concerns
token count and register width. The fixed-size printer uses a finite
public-input table, which need not have a small description. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Source PrivateCoins Assembly
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {a n k w u c : ℕ}

open Wire Games SparseDB QuantumSparseStorage.SlotGates

def width (p : Profile) (w g : ℕ) := size p w (addressWidth p) (g+g) (spare p)

def budget (p : Profile) (w g len : ℕ) :=
  tokenBound p w (addressWidth p) (g+g) (spare p) ((17*Translate.spill p+15)*len)

section
variable [NeZero u] [NeZero c]

def tokens (w g : ℕ) (src : List (Opcode p)) (z : PublicData p u c) :=
  let y := decode (response z) src (Source.start p w u) Hist.empty
  Assembler.emit (listing p (addressWidth p) (g+g) y.1 y.2)

theorem tokens_le (w g : ℕ) (src : List (Opcode p)) (z : PublicData p u c) :
    (tokens w g src z).length ≤ budget p w g src.length := by
  unfold tokens
  refine (token_bound _ _ _ _ _).trans ?_
  have h := decode_length (response z) src (Source.start p w u) Hist.empty
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _)

variable [LinearOrder (Derive p)]

theorem refines (code : (Fin u → Pub p) → List (Opcode p))
    (g : ℕ) (base : Ietf.Primitives)
    (fit : ∀ T pk, Parallel.Fits ((Source.strategy p w u T code).play pk) g g g)
    (hs : ∀ pk, Supported (code pk)) :
    Refines (fun z : PublicData p u c => parse (width p w g) (tokens w g (code z.keys) z)) base
      (fun T => Source.strategy p w u T code) g g g fit := by
  intro v s aux body m
  let pubs := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let dg := (v (0,0)).2.2.1
  dsimp only
  exact columns (canonical p) T dg Hist.empty _ _ _ _ (code pubs) (hs pubs)
    (Source.start p w u) _ _ _ s aux body _ m

end

variable {users caps work : ℕ → ℕ} {X : Type}

theorem width_poly (f : Family p users work) :
    Poly fun n => width p (work n) (f.uniform.time n) :=
  size_poly p f.width_poly (Poly.const _) (f.uniform.polynomial.add f.uniform.polynomial)
    (Poly.const _)

theorem tokens_poly (f : Family p users work) [∀ n, NeZero (users n)] [∀ n, NeZero (caps n)]
    (z : ∀ n, PublicData p (users n) (caps n)) :
    Poly fun n =>
      (tokens (work n) (f.uniform.time n) (f.code n (z n).keys) (z n)).length := by
  have ht := f.uniform.polynomial
  have hl : Poly fun n => (f.code n (z n).keys).length :=
    ht.of_le (fun n => f.uniform.length n _)
  exact (tokenBound_poly p f.width_poly (Poly.const (addressWidth p)) (ht.add ht)
    (Poly.const (spare p)) ((Poly.const (17*Translate.spill p+15)).mul hl)).of_le
      fun n => tokens_le _ _ _ _

variable [LinearOrder (Derive p)]

theorem corresponds_of_words (f : Family p users work)
    (b : Schedule p users caps (fun n => width p (work n) (f.uniform.time n)))
    (base : X → Ietf.Primitives) (n : ℕ) [NeZero (users n)] [NeZero (caps n)]
    (hs : ∀ pk, Supported (f.code n pk))
    (emit : ∀ z, tokens (work n) (f.uniform.time n) (f.code n z.keys) z = b.words n z) :
    Corresponds f b base n := by
  intro x
  have eq : b.build n = fun z => parse (width p (work n) (f.uniform.time n))
      (tokens (work n) (f.uniform.time n) (f.code n z.keys) z) := by
    funext z
    rw [Schedule.build,emit]
  rw [eq]
  exact refines (c:=caps n) (f.code n) (f.uniform.time n) (base x) (f.fit n) hs

variable (u c : ℕ) [NeZero u] [NeZero c] (w : ℕ)
    (src : List (Opcode p)) (hs : Supported src)

def schedule (_hs : Supported src) :
    Schedule p (fun _ => u) (fun _ => c) (fun _ => width p w (src.length+1)) :=
  letI := finite_public p u c
  let print : PublicData p u c → List (Token p) := tokens w (src.length+1) src
  { words := fun _ => print
    uniform := Printer.byInput publicInput print publicInput_exact publicInput_injective
    widthGen := Printer.fixed (List.replicate (width p w (src.length+1)) true) _
    boundGen := Printer.byInputBound publicInput print publicInput_exact publicInput_injective }

theorem corresponds (base : X → Ietf.Primitives) (n : ℕ) :
    Corresponds (Printer.family p (fun _ => u) w src)
      (schedule u c w src hs) base n :=
  corresponds_of_words (Printer.family p (fun _ => u) w src)
    (schedule u c w src hs) base n (fun _ => hs) (fun _ => rfl)

theorem machine_tokens (n : ℕ) (z : PublicData p u c) :
    ((schedule u c w src hs).words n z).length ≤ budget p w (src.length+1) src.length :=
  tokens_le w (src.length+1) src z

/-- This circuit calls the expansion oracle between a controlled frame
exchange and a frame read, with the same wires used for both. -/
theorem example_frame (base : X → Ietf.Primitives) (n : ℕ)
    (x y : Frame p) (j : Fin (replyWidth p)) :
    let xs : List (Opcode p) := [.challenge,.load j,.had,.swap x y,.expand,.read y,.had]
    Corresponds (Printer.family p (fun _ => u) w xs)
      (schedule u c w xs (by simp [xs,allowed])) base n :=
  corresponds u c w _ _ base n

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HeaderGate
