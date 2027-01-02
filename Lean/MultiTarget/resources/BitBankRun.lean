import BitRowsExact
import BitParser

/-! Execute the fixed-width binary bank printer and pass its actual output
to the adaptive front end. Both the machine clock and the parser's charge
are independent of the packet, including all key collisions. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind
open PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxRecDepth 8400
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u : ℕ} (w : ℕ) (cache : Bool) (caps : ℕ → ℕ)
  (n : ℕ) (z : Packet p u (caps n))

def bitsOut :=
  let m := uniform p u w cache caps
  (m.machine.run n (serial cache z) (m.time n)).output

theorem bits_eq : bitsOut w cache caps n z = Demand.Binary.encode (tape z.1.keys w) :=
  ((uniform p u w cache caps).generates n z).2

def generate := Demand.Binary.frontEnd p (slots p u+w) ((uniform p u w cache caps).time n)
  (bitsOut w cache caps n z)

theorem generation :
    let g := (uniform p u w cache caps).time n
    let D := slots p u+w
    let L := tokenCount u (width p)
    generate w cache caps n z =
      some (parse D (tape z.1.keys w),L*Demand.Binary.price p D g) ∧
    L*Demand.Binary.price p D g ≤ g*(4*slot p D g) ∧
    L*slot p D g ≤ g*slot p D g := by
  intro g D L
  have ok := Demand.Binary.front_bound D g (tape z.1.keys w)
    ((uniform p u w cache caps).length n z)
  rw [tokens_exact] at ok
  rw [generate,bits_eq]
  exact ok

theorem listing :
    let g := (uniform p u w cache caps).time n
    let D := slots p u+w
    generate w cache caps n z =
      some (Assembler.script (w:=D) ⟨code z.1.keys w,[],[],0⟩,
        tokenCount u (width p)*Demand.Binary.price p D g) := by
  intro g D
  rw [(generation w cache caps n z).1,tape,StructPort.stream,Assembler.parse_emit]

open Fetch Physical.Suffix

theorem bank_run (h : Tape p) (T : Table p) :
    let g := (uniform p u w cache caps).time n
    let D := slots p u+w
    (generate w cache caps n z).map (fun r =>
      (prepared (gate h T r.1.boot) r.1.initial,r.2)) =
      some (Loader.vector (view p _ w (bank z.1.keys h T,initial p (w+1))),
        tokenCount u (width p)*Demand.Binary.price p D g) ∧
    ∀ i, read (bank z.1.keys h T) i = h (.inl (z.1.keys i)) := by
  intro g D
  rw [(generation w cache caps n z).1,Option.map_some]
  obtain ⟨eq,lookup⟩ := parsed z.1.keys h T w
  exact ⟨congrArg (fun a => some (a,tokenCount u (width p)*Demand.Binary.price p D g)) eq,lookup⟩

/-- Every command pays the full record price. Returning the input head
after the two public-key copies per user adds the quadratic term. -/
def stateCount (p : Profile) (u : ℕ) :=
  tokenCount u (width p)*Demand.Binary.stride p + 2*(u*u*Demand.Binary.keyWidth p) + 2 - 2*u

theorem stateCount_eq (p : Profile) (u w : ℕ) :
    (machine p u w).states = stateCount p u := by
  unfold stateCount Demand.Binary.stride
  rw [← states p u w,Nat.add_sub_cancel]

def printScan (p : Profile) (u w n : ℕ) :=
  let g := n + stateCount p u
  g + tokenCount u (width p)*Demand.Binary.price p (slots p u+w) g

def timeBound (p : Profile) (u w n d : ℕ) :=
  printScan p u w n +
    (u * (width p + (2*localRate (portWidth p) + 4) +
      2*queryWork d (Figure5LimitedEncoding.bits p)) + 1)

/-- The simultaneous budget for the printer configuration, including
input and output, and one slot per parsed token. -/
def spaceBound (p : Profile) (u w n c : ℕ) (cache : Bool) :=
  let a := inputSize p u c + (if cache then u*(p.n*(p.n*p.d)) else 0)
  11*n + 9*stateCount p u + 3*a + 10 +
    tokenCount u (width p)*slot p (slots p u+w) (n+stateCount p u)

theorem budget (d : ℕ) :
    let m := uniform p u w cache caps
    let L := tokenCount u (width p)
    (generate w cache caps n z).map (fun r => m.time n + r.2) = some (printScan p u w n) ∧
    printScan p u w n + blockPhysical d (code z.1.keys w) ≤ timeBound p u w n d ∧
    ∀ k ≤ m.time n, (m.machine.run n (serial cache z) k).space +
      L*slot p (slots p u+w) (m.time n) ≤ spaceBound p u w n (caps n) cache := by
  intro m L
  have clock : m.time n = n+stateCount p u := congrArg (n+·) (stateCount_eq p u w)
  refine ⟨?_,Nat.add_le_add_left (price z.1.keys w d) _,?_⟩
  · rw [(generation w cache caps n z).1,Option.map_some]
    change some (m.time n + L*Demand.Binary.price p (slots p u+w) (m.time n)) = _
    rw [clock]
    rfl
  · intro k hk
    have live : (m.machine.run n (serial cache z) k).space ≤
        11*n + 9*(machine p u w).states + 3*(serial cache z).length + 10 :=
      Simulation.UniformCircuit.Serial.Bank.live (Demand.Binary.keyWidth p) n
        (plan p u w) _ k hk
    rw [stateCount_eq,serial_exact] at live
    rw [clock]
    exact Nat.add_le_add_right live _

open Simulation (Poly)

/-- The numerical bounds remain polynomial for varying user counts,
work widths, challenge counts and private-query budgets. The fixed-width
printer itself is specialized to the user count and work width. -/
theorem budgets_poly (p : Profile) (cache : Bool) {users work c d : ℕ → ℕ}
    (hu : Poly users) (hw : Poly work) (hc : Poly c) (hd : Poly d) :
    Poly (fun i => timeBound p (users i) (work i) i (d i)) ∧
    Poly (fun i => spaceBound p (users i) (work i) i (c i) cache) := by
  have bits := hu.mul (Poly.const (width p))
  have half : Poly (fun i => (slots p (users i)*slots p (users i)+5*slots p (users i))/2) :=
    ((bits.mul bits).add ((Poly.const 5).mul bits)).of_le (fun _ => Nat.div_le_self _ _)
  have count : Poly (fun i => tokenCount (users i) (width p)) :=
    (half.add (hu.mul (((Poly.const 6).mul bits).add (Poly.const 22)))).add (Poly.const 4)
  have ctrl : Poly (fun i => stateCount p (users i)) :=
    (((count.mul (Poly.const (Demand.Binary.stride p))).add ((Poly.const 2).mul
      ((hu.mul hu).mul (Poly.const (Demand.Binary.keyWidth p))))).add (Poly.const 2)).sub
      (g:=fun i => 2*users i)
  have clock := Poly.size.add ctrl
  have wire : Poly (fun i => slot p (slots p (users i)+work i) (i+stateCount p (users i))) :=
    (((Poly.const _).add ((Poly.const 3).mul ((bits.add hw).add (Poly.const 1)))).add
      (Poly.const 5)).add (clock.add (Poly.const 1))
  have scan : Poly (fun i => printScan p (users i) (work i) i) :=
    clock.add (count.mul ((((Poly.const 4).mul wire).add (Poly.const _)).add (Poly.const _)))
  have hash : Poly (fun i => queryWork (d i) (Figure5LimitedEncoding.bits p)) :=
    ((Poly.const 2).mul (((Poly.const 2).mul hd).mul (Poly.const _))).add (Poly.const _)
  have suffix : Poly (fun i => if cache then users i*(p.n*(p.n*p.d)) else 0) := by
    cases cache
    · exact Poly.const 0
    · exact hu.mul (Poly.const _)
  have data := (inputSize_poly p hu hc).add suffix
  exact ⟨scan.add ((hu.mul ((Poly.const _).add ((Poly.const 2).mul hash))).add (Poly.const 1)),
    (((((Poly.const 11).mul Poly.size).add ((Poly.const 9).mul ctrl)).add
      ((Poly.const 3).mul data)).add (Poly.const 10)).add (count.mul wire)⟩

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Reply.Digest.Rows
