import PackedPrintBennett
import PackedPrintLoad
import PackedPrintUniform

/-! Source-independent combinators for building the five executable pass
bodies. The operation lists and executable binary readers are constructed
together. Only the index tuples reached by the two enclosing loops matter.
For unreachable passes the resulting lists have no semantic obligations. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit UniformCircuit.Routine
open QuantumPuncture.Rewind.Control.Structural
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)
open Source.Adaptive.Readout.Bennett (Formula)
open Routed (Ops sweep)
variable {d : ℕ} {Γ : Scope}

/-- Program and code generator with the same live indices. -/
structure Recipe (p : Profile) (u c w : ℕ → ℕ) (d : ℕ) (Γ : Scope) where
  ops : ∀ n, Packet p (u n) (c n) → List ℕ → Ops p (w n)
  layer : At p u c d Γ (fun n z r => ins (ops n z r))

namespace Recipe

def primitive (h : Bool) : Recipe p u c w d Γ where
  ops _ _ _ := [if h then .privateHash else .shared]
  layer := by
    cases h
    · exact Layer.fixed [literal .expand,literal .reset]
    · exact Layer.fixed [literal .hash,literal .reset]

def tap (z : Ticker d w) (j : ReplyPin p) (a : Pin p u c w d Γ) : Recipe p u c w d Γ where
  ops n x r := [.tap j (a.wire n x r)]
  layer := (issue a .zero .zero (.tap,ReplyPin.mask (initial p 0).1 j,(initial p 0).1) z).congr
    (by intros;rw [ins,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl)

def signal (src : Option (ReplyPin p)) (j : ReplyPin p) : Token p :=
  match src with
  | none => (.poke,ReplyPin.mask (initial p 0).1 j,(initial p 0).1)
  | some k => (.shear,ReplyPin.mask (initial p 0).1 k,ReplyPin.mask (initial p 0).1 j)

def drive (z : Ticker d w) (src : Option (ReplyPin p)) (j : ReplyPin p)
    (a : Pin p u c w d Γ) : Recipe p u c w d Γ where
  ops n x r := [.drive src j (a.wire n x r)]
  layer :=
    (issue a .zero .zero (signal src j) z).congr
      (by intros;rw [ins,List.flatMap_cons,List.flatMap_nil,List.append_nil];cases src <;> rfl)

def gates (z : Ticker d w) (gs : List (Gate p u c w d Γ)) : Recipe p u c w d Γ :=
  ⟨fun n x r => (Gate.realize gs n x r).map Op.localGate,Gate.compile z gs⟩

def bennett {I : Type} (z : Ticker d w) (b : Wiring I p u c w d Γ) (f : Formula I) :
    Recipe p u c w d Γ :=
  ⟨fun n x r => (f.bennettXorCodes (b.bank n x r f.nodes) (Header p)).map Op.localGate,b.emit f z⟩

def load (q : Unary w) : Recipe p u c w d Γ :=
  ⟨fun n z _ => sweep (Load.bit (w:=w) z) (w n),Load.generate q p⟩

def append (a b : Recipe p u c w d Γ) : Recipe p u c w d Γ :=
  ⟨fun n z ctx => a.ops n z ctx ++ b.ops n z ctx,
   (a.layer.append b.layer).congr (by intros;exact List.flatMap_append.symm)⟩

def select {j : ∀ n, Packet p (u n) (c n) → List ℕ → ℕ}
    (index : Counter (PacketBits p u c) d j) (a b : Recipe p u c w d Γ) :
    Recipe p u c w d Γ :=
  ⟨fun n z r => if (serial true z)[j n z r]? = some true then a.ops n z r else b.ops n z r,
    (Layer.select index a.layer b.layer).congr (by intros;split <;> rfl)⟩

private theorem ins_loop {m : ℕ} (f : List ℕ → Ops p m) (r : List ℕ) (i k : ℕ) :
    iterations (fun ctx => ins (f ctx)) r i k = ins (iterations f r i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iterations,iterations,ih]
    exact List.flatMap_append.symm

def loop {v : ℕ → ℕ} (q : Unary v) (s : ℕ)
    (a : Recipe p u c w (d+2) (nested Γ (fun n => s*v n))) : Recipe p u c w d Γ :=
  ⟨fun n z r => iterations (a.ops n z) r 0 (s*v n),
    (Layer.loop q s a.layer).congr (fun _ _ _ _ => ins_loop _ _ _ _)⟩

theorem primitive_meter (h : Bool) (n R : ℕ) :
    (primitive (p:=p) (u:=u) (c:=c) (w:=w) (d:=d) (Γ:=Γ) h).layer.meter n R =
      Layer.fixedCost p 2 := by
  have eq (tag : Tag) :=
    Layer.fixed_meter (u:=u) (c:=c) (d:=d) (Γ:=Γ) (p:=p) [literal tag,literal .reset] n R
  cases h
  · exact eq .expand
  · exact eq .hash

theorem tap_meter (z : Ticker d w) (j : ReplyPin p) (a : Pin p u c w d Γ) (n R : ℕ) :
    (tap z j a).layer.meter n R ≤ issuePrice p (a.charge .incA n R + 2 + 2) (z.cap n R) :=
  issue_meter a .zero .zero (.tap,ReplyPin.mask (initial p 0).1 j,(initial p 0).1) z n R

theorem drive_meter (z : Ticker d w) (src : Option (ReplyPin p)) (j : ReplyPin p)
    (a : Pin p u c w d Γ) (n R : ℕ) :
    (drive z src j a).layer.meter n R ≤ issuePrice p (a.charge .incA n R + 2 + 2) (z.cap n R) :=
  issue_meter a .zero .zero (signal src j) z n R

end Recipe
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
