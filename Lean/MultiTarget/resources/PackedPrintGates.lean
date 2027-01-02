import PackedPrintPins

/-! Binary emission of addressed gates. The address-cost parameter is
measured on the actual operands at each live stack size. The program
contains no branch indexed by complete formula valuations. -/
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}
open Assembler (ins literal)
open Streaming (atReg Counter)
open Streaming.Box (Unary marks)
open Streaming.Script (iterations forCounter)
open Demand.Binary (encode encoded_size)
open Layer (fixed fixedCost)
variable {d : ℕ} {Γ : Scope}

def issue (a b e : Pin p u c w d Γ) (op : Token p) (z : Ticker d w) :
    At p u c d Γ (fun n x ctx => Assembler.issue (a.wire n x ctx)
      (b.wire n x ctx) (e.wire n x ctx) op) :=
  let i := ((a.run .incA z).append (b.run .incB z)).append (e.run .incC z)
  ((fixed [literal .reset]).append i).append (fixed [op,literal .reset])

def issuePrice (p : Profile) (cap width : ℕ) :=
  fixedCost p 1 + (cap + 3*width) + fixedCost p 2

theorem issue_meter (a b e : Pin p u c w d Γ) (op : Token p) (z : Ticker d w) (n R : ℕ) :
    (issue a b e op z).meter n R ≤ issuePrice p
      (a.charge .incA n R + b.charge .incB n R + e.charge .incC n R) (z.cap n R) := by
  have ha := a.run_meter .incA z n R
  have hb := b.run_meter .incB z n R
  have he := e.run_meter .incC z n R
  have h (l : List (Token p)) :=
    Layer.fixed_meter (u:=u) (c:=c) (d:=d) (Γ:=Γ) l n R
  let i := ((a.run .incA z).append (b.run .incB z)).append (e.run .incC z)
  change (((fixed [literal .reset]).append i).append (fixed [op,literal .reset])).meter n R ≤ _
  unfold i issuePrice
  simp only [Layer.append_meter,h,List.length_cons,List.length_nil,Nat.zero_add,show (1:ℕ)+1=2 by rfl]
  omega

inductive Gate (p : Profile) (u c w : ℕ → ℕ) (d : ℕ) (Γ : Scope)
  | x (a : Pin p u c w d Γ)
  | cx (a b : Pin p u c w d Γ)
  | ccx (a b e : Pin p u c w d Γ)
  | had (a : Pin p u c w d Γ)
  | t (a : Pin p u c w d Γ)
  | tdg (a : Pin p u c w d Γ)
  | read (x : Header p) (a : Pin p u c w d Γ)
  | swap (x y : Header p) (a : Pin p u c w d Γ)

namespace Gate

def localAt (n : ℕ) (z : Packet p (u n) (c n)) (r : List ℕ) :
    Gate p u c w d Γ → Local (Header p) (w n+1)
  | .x a => .x (a.wire n z r)
  | .cx a b => .cx (a.wire n z r) (b.wire n z r)
  | .ccx a b e => .ccx (a.wire n z r) (b.wire n z r) (e.wire n z r)
  | .had a => .had (a.wire n z r)
  | .t a => .t (a.wire n z r)
  | .tdg a => .tdg (a.wire n z r)
  | .read head a => .read head (a.wire n z r)
  | .swap head y a => .swap head y (a.wire n z r)

def parts : Gate p u c w d Γ → Pin p u c w d Γ × Pin p u c w d Γ × Pin p u c w d Γ × Token p
  | .x a => (a,.zero,.zero,literal .flip)
  | .cx a b => (a,b,.zero,literal .cx)
  | .ccx a b e => (a,b,e,literal .ccx)
  | .had a => (a,.zero,.zero,literal .had)
  | .t a => (a,.zero,.zero,literal .t)
  | .tdg a => (a,.zero,.zero,literal .tdg)
  | .read head a => (a,.zero,.zero,.read,head,(initial p 0).1)
  | .swap head y a => (a,.zero,.zero,.swap,head,y)

def emit (g : Gate p u c w d Γ) (z : Ticker d w) :
    At p u c d Γ (fun n x r => Assembler.instruction (.localGate (localAt n x r g))) :=
  (issue g.parts.1 g.parts.2.1 g.parts.2.2.1 g.parts.2.2.2 z).congr (by
    intro n x r _
    cases g <;> rfl)

def charge (n R : ℕ) (g : Gate p u c w d Γ) :=
  g.parts.1.charge .incA n R + g.parts.2.1.charge .incB n R + g.parts.2.2.1.charge .incC n R

theorem emit_meter (g : Gate p u c w d Γ) (z : Ticker d w) (n R : ℕ) :
    (g.emit z).meter n R ≤ issuePrice p (charge n R g) (z.cap n R) :=
  issue_meter _ _ _ _ _ _ _

def adj : Gate p u c w d Γ → Gate p u c w d Γ
  | .t a => .tdg a
  | .tdg a => .t a
  | g => g

theorem adj_local (n : ℕ) (x : Packet p (u n) (c n)) (r : List ℕ) (g : Gate p u c w d Γ) :
    localAt n x r g.adj = (localAt n x r g).dagger := by cases g <;> rfl

def realize (gs : List (Gate p u c w d Γ)) (n : ℕ) (x : Packet p (u n) (c n)) (r : List ℕ) :=
  gs.map (localAt n x r)

def instructions (gs : List (Gate p u c w d Γ)) : Words p u c :=
  fun n x r => ins ((realize gs n x r).map Op.localGate)

def compile (z : Ticker d w) : (gs : List (Gate p u c w d Γ)) → At p u c d Γ (instructions gs)
  | [] => fixed []
  | g::gs => (g.emit z).append (compile z gs)

def peak (n R : ℕ) (gs : List (Gate p u c w d Γ)) := (gs.map (charge n R)).foldr max 0

theorem compile_meter (gs : List (Gate p u c w d Γ)) (z : Ticker d w) (n R M : ℕ)
    (le : peak n R gs ≤ M) :
    (compile z gs).meter n R ≤ gs.length * issuePrice p M (z.cap n R) + fixedCost p 0 := by
  induction gs with
  | nil =>
    rw [List.length_nil,zero_mul,zero_add]
    exact (Layer.fixed_meter (p:=p) (u:=u) (c:=c) (d:=d) (Γ:=Γ) [] n R).le
  | cons g gs ih =>
    have em := g.emit_meter z n R
    change max (charge n R g) (peak n R gs) ≤ M at le
    obtain ⟨h,tail⟩ := max_le_iff.mp le
    have b := ih tail
    rw [List.length_cons,Nat.succ_mul]
    change ((g.emit z).append (compile z gs)).meter n R ≤ _
    rw [Layer.append_meter]
    unfold issuePrice at *
    omega

end Gate
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
