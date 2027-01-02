import PackedPrintPacket

/-! Concrete gate sequences of variable length. The program writes one
X at each selected packet offset, in order. The number of controls does
not depend on packet length or on the number of selected offsets. -/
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
namespace Load
open Streaming.Script (loopTime loopStates iterations_ofFn)
open Streaming.Box (duplicateCost duplicate)
open Routed (sweep)
open Layer (fixed fixedCost)
variable {d : ℕ} {Γ : Scope} (q : Unary w)

def bit (z : Packet p (u n) (c n)) (j : ℕ) : Routed.Ops p (w n) :=
  if (serial true z)[j]? = some true then [.localGate (.x ⟨min j (w n),by omega⟩)] else []

def index (p : Profile) :=
  Counter.reg (input:=PacketBits p u c) (d:=d+2) (1 : Fin (d+2))

def addr (p : Profile) : Pin p u c w (d+2) (nested Γ (fun n => 1*w n)) :=
  Pin.ofCounter (index (u:=u) (c:=c) (d:=d) p) (by
    intro n z r h
    match r with
    | i::j::r =>
      change j ≤ w n
      have : i+j+1 = 1*w n := h.2
      omega
    | [] | [_] => contradiction)

def one (p : Profile) : At p u c (d+2) (nested Γ (fun n => 1*w n))
    (fun _ z r => ins (bit (w:=w) z (atReg 1 r))) :=
  let flip := (Gate.x (addr (d:=d) (Γ:=Γ) (u:=u) (c:=c) (w:=w) p)).emit (Ticker.size q)
  (Layer.select (index p) flip (fixed [])).congr (by
    intro n z r _
    unfold bit
    rw [show ((1:Fin (d+2)):ℕ) = 1 by rfl]
    split
    · rw [ins,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    · rfl)

def generate (p : Profile) : At p u c d Γ
    (fun n z _ => ins (sweep (bit (w:=w) z) (w n))) :=
  (Layer.loop q 1 (one (d:=d) (Γ:=Γ) (u:=u) (c:=c) q p)).congr (by
    intro n z r _
    rw [iterations_ofFn _ _ _ _ (fun j => ins (bit (w:=w) (u:=u) (c:=c) z j))
      (by intros;rfl),Routed.IndexedBlocks.sweep_list]
    simp only [one_mul,Nat.zero_add]
    rfl)

theorem capacity (n : ℕ) :
    (generate (d:=d) (Γ:=Γ) (u:=u) (c:=c) q p).ticks n = w n * (3*w n+3) := by
  change 1*w n * (1+(w n+w n+w n)+2+0) = _
  ring

def cursorCost (p : Profile) (R : ℕ) :=
  loopStates (duplicate (α:=Bool) 1).states (23+2*portWidth p+1) +
    loopTime (duplicateCost (R+1)+R) R (23+2*portWidth p+1)

def price (p : Profile) (n R : ℕ) :=
  let S := Layer.frame q 1 n R
  let width := (Ticker.size (d:=d+2) q).cap n S
  Layer.loopCap q 1 n R
    (Layer.readPrice (index (d:=d) (u:=u) (c:=c) p) n S +
      issuePrice p (cursorCost p S + 2 + 2) width + 2*fixedCost p 0)

theorem meter (n R : ℕ) :
    (generate (d:=d) (Γ:=Γ) (u:=u) (c:=c) q p).meter n R ≤
    price (d:=d) (u:=u) (c:=c) q p n R := by
  let S := Layer.frame q 1 n R
  let z := Ticker.size (d:=d+2) q
  let a := addr (d:=d) (Γ:=Γ) (u:=u) (c:=c) (w:=w) p
  let g := Gate.x a
  let k := index (d:=d) (u:=u) (c:=c) p
  let b := fixed (u:=u) (c:=c) (p:=p) (d:=d+2) (Γ:=nested Γ (fun n => 1*w n)) []
  have h : Gate.charge n S g = cursorCost p S + 2 + 2 := by
    have h₀ (op : Tag) :
        (Pin.zero (p:=p) (u:=u) (c:=c) (w:=w) (d:=d+2) (Γ:=nested Γ (fun n => 1*w n))).charge op n S = 2 := by
      unfold Pin.zero
      rw [Pin.const_charge]
      simp
    change a.charge .incA _ _ + (Pin.zero (p:=p) (u:=u) (c:=c) (w:=w) (d:=d+2)
      (Γ:=nested Γ (fun n => 1*w n))).charge .incB n S +
      (Pin.zero (p:=p) (u:=u) (c:=c) (w:=w) (d:=d+2)
        (Γ:=nested Γ (fun n => 1*w n))).charge .incC n S = _
    rw [h₀,h₀]
    unfold a addr
    rw [Pin.ofCounter_charge]
    rfl
  have le := Gate.emit_meter g z n S
  rw [h] at le
  have e := Layer.select_meter k (g.emit z) b n S
  have empty : b.meter n S = fixedCost p 0 := Layer.fixed_meter _ _ _
  rw [empty] at e
  have j := e.trans (Nat.add_le_add_right (Nat.add_le_add_left le _) _)
  exact Layer.loop_meter (d:=d) (Γ:=Γ) q 1 (one (u:=u) (c:=c) q p) n R _ j

end Load
end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Packed
