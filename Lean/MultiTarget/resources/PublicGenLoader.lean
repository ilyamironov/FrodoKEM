import PublicGenWidth
import WidePrintPoly

namespace Frodo.Security.SeedOnly.UniformGate.PublicGen
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open MatrixOracle.Packed
open QuantumSparseStorage.SlotGates (addressWidth)
open UniformCircuit.Routine.Streaming.Box (Unary)
open Diagonal (Good)
open scoped Classical
noncomputable section
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

/-! A binary printer for the loader on the actual detector board. The
spare high wires of the compact controller contribute no address moves.
The same program prints the initial operations of every probe, including
the terminal one. Its only input besides the unary index is the serialized
public packet. -/
open Assembler (ins literal)
open Layer (fixed fixedCost)
open Shadow.Print (combine bankPrice)
open WideRead.Board (loader)
open SynthReader (bits tokens cap recover charge recover_bits bits_le)
open Structural.Control StructPort.Route

theorem loader_words {p : Profile} {u c : ℕ} (w q k : ℕ) (z : Packet p u c) :
    ins (loader w q k z) = ins (Shadow.pre z (WideRead.span p w q k)) :=
  (Shadow.Print.bank_eq z _ _).trans (Shadow.Print.pre_words z _).symm

theorem loader_length {p : Profile} {u c : ℕ} (w q k : ℕ) (z : Packet p u c) :
    (loader w q k z).length = u*(p.secBytes*8+8) := by
  rw [loader,BitSparse.Project.onBank,Placement.length_lift,BitRecord.Reply.Digest.Rows.size]

namespace Loader
open Expr (K)
variable (x : Input)

abbrev width (i : ℕ) := WideRead.Board.width x.p (x.w i) (x.u i) (x.c i) (x.q i) (K x i)
def ops (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) : List (Op x.p (width x i + 1)) :=
  loader (x.w i) (x.q i) (K x i) z

def spanGen : Unary (fun i => WideRead.span x.p (x.w i) (x.q i) (K x i)) :=
  ((Expr.span.gen x).cast (Expr.span_eq x)).generate

def body {d : ℕ} {Γ : Scope} :
    At x.p x.u x.c d Γ (fun i z _ => ins (ops x i z)) :=
  (Shadow.Print.bank (C:=x.c) (d:=d) (Γ:=Γ) x.p (spanGen x) x.users).congr
    (fun i z _ _ => (loader_words (x.w i) (x.q i) (K x i) z).symm)

def plan : At x.p x.u x.c 0 root (fun i z _ => Placement.tokens (ops x i z)) :=
  (((fixed [literal .boot]).append (body x)).append
    (fixed [literal .reset,literal .tail,literal .reset])).congr (by
      intro i z r _
      simp [Placement.tokens,Placement.listing,Assembler.emit,Assembler.segments,
        Assembler.move]
      rfl)

private def ofPlan {p : Profile} {U C W : ℕ → ℕ}
    (xs : ∀ i, Packet p (U i) (C i) → List (Op p (W i+1)))
    (a : At p U C 0 root (fun i z _ => Placement.tokens (xs i z))) :
    Uniform (PacketBits p U C) (fun i z => bits (xs i z)) :=
  (a.body.congr (fun n z r _ => (a.spec n z r trivial).1)).uniform

private theorem ofPlan_cost {p : Profile} {U C W : ℕ → ℕ}
    (xs : ∀ i, Packet p (U i) (C i) → List (Op p (W i+1)))
    (a : At p U C 0 root (fun i z _ => Placement.tokens (xs i z)))
    (i g : ℕ) (h : a.meter i 0 ≤ g) :
    (ofPlan xs a).machine.states + a.clock.uniform.machine.states +
      (ofPlan xs a).time i + a.clock.uniform.time i ≤ g := h

def printer : Uniform (PacketBits x.p x.u x.c) (fun i z => bits (ops x i z)) :=
  ofPlan (ops x) (plan x)

def cost (i : ℕ) :=
  fixedCost x.p 1 + bankPrice x.p (spanGen x) x.users i 0 + fixedCost x.p 3

theorem body_meter {d : ℕ} {Γ : Scope} (i R : ℕ) :
    (body (d:=d) (Γ:=Γ) x).meter i R ≤ bankPrice x.p (spanGen x) x.users i R :=
  Shadow.Print.bank_cost (C:=x.c) (d:=d) (Γ:=Γ) (spanGen x) x.users i R

theorem measurement (i : ℕ) :
    (printer x).machine.states + (plan x).clock.uniform.machine.states +
      (printer x).time i + (plan x).clock.uniform.time i ≤ cost x i := by
  apply ofPlan_cost (ops x) (plan x) i
  have h (xs : List (Token x.p)) :=
    (Layer.fixed_meter (u:=x.u) (c:=x.c) (d:=0) (Γ:=root) xs i 0).le
  exact combine (combine (h [literal .boot])
    (body_meter (d:=0) (Γ:=root) x i 0))
    (h [literal .reset,literal .tail,literal .reset])

def budget (i : ℕ) := cap x.p (width x i + 1) (x.u i*(x.p.secBytes*8+8))

theorem length (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) :
    (bits (ops x i z)).length ≤ budget x i :=
  bits_le _ (loader_length (x.w i) (x.q i) (K x i) z).le

theorem generated (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) :
    let f := printer x
    let stream := (f.machine.run i (serial true z) (f.time i)).output
    stream = bits (ops x i z) ∧
    recover x.p (width x i+1) (budget x i) stream =
      some (block (ops x i z),charge (ops x i z) (budget x i)) := by
  intro f stream
  have e : stream = bits (ops x i z) := (f.generates i z).2
  exact ⟨e,by rw [e]; exact (recover_bits _ (Nat.succ_pos _) (length x i z)).1⟩

theorem initial_segment (i : ℕ) [NeZero (x.u i)] (z : Packet x.p (x.u i) (x.c i))
    (source : List (Source.Opcode x.p)) (fit : source.length ≤ x.q i)
    (j : Fin (SynthReader.Detector.count (x.q i))) :
    ∃ rest, (SynthReader.Detector.before (x.w i) (x.q i) (K x i) z source fit).rows j =
      ops x i z ++ rest := by
  simp only [SynthReader.Detector.before,WideRead.Board.prepareOps,List.append_assoc]
  exact ⟨_,rfl⟩

theorem loaded (i : ℕ) (z : Packet x.p (x.u i) (x.c i)) (h : Tape x.p) (T : Table x.p)
    (r : Register x.p (WideRead.span x.p (x.w i) (x.q i) (K x i))) :
    Fetch.Pull h T (ops x i z)
      (WideRead.Board.before (x.w i) (x.u i) (x.c i) (x.q i) (K x i) r)
      (WideRead.Board.afterBank (x.w i) (x.q i) (K x i) z h T r) :=
  WideRead.Board.loaded _ _ _ z h T r

private theorem size_good {N : ℕ → ℕ} {X : ℕ → Input} (h : Stable N X)
    (a : Expr) {f : Input → ℕ → ℕ} (e : ∀ x i, a.eval x i = f x i) :
    Good N (fun i => ((a.gen (X i)).cast (e (X i))).generate) :=
  ⟨h.users.index,(a.good h).control,(a.good h).clock⟩

theorem cost_poly {N : ℕ → ℕ} {X : ℕ → Input} (h : Stable N X) :
    Poly fun i => cost (X i) (N i) := by
  have hp : Poly fun i => portWidth (X i).p := Param.port.poly h
  have hg : Good N (fun i => spanGen (X i)) :=
    size_good h Expr.span (f:=fun x i => WideRead.span x.p (x.w i) (x.q i) (K x i)) Expr.span_eq
  have row := Shadow.Print.Varying.perRow (P:=fun i => (X i).p) hp hg h.users
    (h.users.register 1 (Poly.const 0))
  exact ((Diagonal.fixed (P:=fun i => (X i).p) hp 1).add
    (h.users.loop 1 (Poly.const 0) row)).add (Diagonal.fixed (P:=fun i => (X i).p) hp 3)

end Loader
end
end Frodo.Security.SeedOnly.UniformGate.PublicGen
