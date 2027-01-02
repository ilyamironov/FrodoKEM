import WidePrintDigest
import WidePrintPoly

/-! An actual binary target for digest preparation. The description
machine, token clock and width machine are produced from the three
unary size generators. The parser consumes the real generated stream. -/
namespace Frodo.Security.SeedOnly.UniformGate.Shadow.Print
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind RewindAmplify PrivateCoins Assembly MatrixOracle Routed
open Physical.Suffix
open MatrixOracle.Packed
open Assembler (ins literal)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w n k : ℕ}
open UniformCircuit.Routine.Streaming.Box (Unary)
open Layer (fixed fixedCost)
variable {U W C K : ℕ → ℕ}
  (a : Unary W) (b : Unary U) (k : Unary K)

def span (p : Profile) (U W K : ℕ → ℕ) (i : ℕ) :=
  Wide.span p (region p (U i) (W i) (K i))

def spanTicker (p : Profile) : Ticker 0 (span p U W K) :=
  let small := Ticker.const (d:=0) (2*portWidth p+3)
  let rows := Ticker.times (d:=0) b (fieldWidth p) (Ticker.const 1)
  (((small.plus (Ticker.size a)).plus rows).plus (Ticker.size k)).cast (by
    intro i
    dsimp only [span,Wide.span,region,fields,fieldWidth]
    change 2*portWidth p+3+W i+p.secBytes*8*U i*1+K i =
      portWidth p+(W i+(U i*(p.secBytes*8)+K i)+1)+(portWidth p+2)
    ring)

def script (p : Profile) (K : ℕ → ℕ) : At p U C 0 root
    (fun i z _ => Placement.tokens (init z (W i) (K i))) :=
  let g := build (C:=C) (d:=0) (Γ:=root) p a b K
  (((fixed [literal .boot]).append g).append
    (fixed [literal .reset,literal .tail,literal .reset])).congr (by
      intro i z r _
      simp [Placement.tokens,Placement.listing,Assembler.emit,Assembler.segments,
        Assembler.move]
      rfl)

private def assemble {w : ℕ → ℕ} (word : ∀ i, Packet p (U i) (C i) → List (Token p))
    (plan : At p U C 0 root (fun i z _ => word i z)) (size : Ticker 0 w) :
    Streamed.Target p U C w where
  readCache := true
  words := word
  output := (plan.body.congr (fun n z r _ => (plan.spec n z r trivial).1)).uniform
  widthGen := size.generate
  clock := plan.ticks
  clockGen := plan.clock.uniform
  fit n z := (plan.spec n z [] trivial).2

private theorem assembly_cost {w : ℕ → ℕ} (word : ∀ i, Packet p (U i) (C i) → List (Token p))
    (plan : At p U C 0 root (fun i z _ => word i z)) (size : Ticker 0 w)
    (i E : ℕ) (h : plan.meter i 0 ≤ E) :
    let m := assemble word plan size
    m.output.machine.states + m.clockGen.machine.states +
    m.output.time i + m.clockGen.time i + (m.widthGen.machine.states + m.widthGen.time i) ≤
    E + size.cap i 0 :=
  Nat.add_le_add h (size.bound i 0)

def target (p : Profile) : Streamed.Target p U C (span p U W K) :=
  assemble (fun i z => Placement.tokens (init z (W i) (K i)))
    (script a b p K) (spanTicker a b k p)

theorem generated (n : ℕ) (A : Oracle p) (z : Wire.PublicData p (U n) (C n))
    (h : Tape p) (T : Table p) :
    let m := target (C:=C) a b k p
    let packet := (z,registered A z.keys)
    let code := init packet (W n) (K n)
    m.raw n A z = Demand.Binary.encode (Placement.tokens code) ∧
    (m.build n A z).boot = block code ∧
    prepared (Assembly.gate h T (m.build n A z).boot) (initial p _) =
      Loader.vector (Wide.store (loaded packet (W n) (K n) h T)) := by
  intro m packet code
  have e : (m.build n A z).boot = block code := by
    rw [Streamed.Target.build_eq]
    exact Placement.parsed code
  have ser : serial true (m.packet n A z) = serial true packet := by
    simp only [m,packet,Streamed.Target.packet,target,assemble,ite_true,Port.fill_clean]
  refine ⟨?_,e,?_⟩
  · change (m.output.machine.run n (serial true (m.packet n A z)) (m.output.time n)).output = _
    rw [ser]
    exact (m.output.generates n packet).2
  · rw [e]
    exact init_run packet _ _ h T

def genPrice (p : Profile) (i : ℕ) :=
  fixedCost p 1 + bill p a b i 0 + fixedCost p 3 + (spanTicker a b k p).cap i 0

theorem script_cost (n : ℕ) :
    (script (C:=C) a b p K).meter n 0 ≤ fixedCost p 1 + bill p a b n 0 + fixedCost p 3 := by
  have h (xs : List (Token p)) :=
    (Layer.fixed_meter (u:=U) (c:=C) (d:=0) (Γ:=root) xs n 0).le
  exact combine (combine (h [literal .boot])
    (build_cost (C:=C) (d:=0) (Γ:=root) (K:=K) (p:=p) a b n 0))
    (h [literal .reset,literal .tail,literal .reset])

theorem preservation {t l : ℕ → ℕ} (hu : Poly U) (hc : Poly C) (ht : Poly t)
    (hl : Poly fun n => 2^l n) :
    let m := target (C:=C) a b k p
    Poly (fun n => m.time n (t n) (l n)) ∧ Poly (fun n => m.space n (t n) (l n)) :=
  (target (C:=C) a b k p).preservation hu hc ht hl


theorem measurement (i : ℕ) :
    let m := target (C:=C) a b k p
    m.output.machine.states + m.clockGen.machine.states +
    m.output.time i + m.clockGen.time i + (m.widthGen.machine.states + m.widthGen.time i) ≤
    genPrice a b k p i :=
  assembly_cost (fun j z => Placement.tokens (init z (W j) (K j)))
    (script (C:=C) a b p K) (spanTicker a b k p) i _ (script_cost a b i)

section
open Diagonal (Good)
variable {P : ℕ → Profile} {N D : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}
    {f : ∀ i, Unary (X i)} {g : ∀ i, Unary (Y i)} {h : ∀ i, Unary (Z i)}

theorem generator_poly (hp : Poly fun i => portWidth (P i))
    (ha : Good N f) (hb : Good N g) (hk : Good N h) :
    Poly (fun i => genPrice (f i) (g i) (h i) (P i) (N i)) := by
  have t := Poly.const 2
  have z := Poly.const 0
  have base := t.mul ((((t.mul hp).add (Poly.const 3))).add (Poly.const 1))
  have hf := Varying.field hp
  have rows := (Varying.controls (Varying.table hf hb) (Poly.const 4)).add
    (Varying.time (Varying.count hf hb z) z (Poly.const 4))
  have sz := (((base.add (ha.unary 0 z)).add rows).add (hk.unary 0 z))
  exact (((Diagonal.fixed hp 1).add (Varying.full hp ha hb z)).add (Diagonal.fixed hp 3)).add sz

theorem primitive_poly (hp : Poly fun i => portWidth (P i))
    (hb : Good N g) (hd : Poly D) :
    Poly (fun i => operationPrice (P i) (Y i (N i)) (D i)) := by
  have ha : Poly (fun i => Figure5LimitedEncoding.bits (P i)) := by
    apply hp.of_le
    intro i
    unfold portWidth;omega
  have two := Poly.const 2
  have row := ((Varying.field hp).add
    ((two.mul (localRate_poly hp)).add (Poly.const 4))).add (two.mul (finite_coins hd ha).1)
  exact (hp.add (hb.value.mul row)).add (Poly.const 1)

end
end
end Frodo.Security.SeedOnly.UniformGate.Shadow.Print
