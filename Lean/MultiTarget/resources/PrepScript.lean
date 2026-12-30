import PrepPacked
import MonitorMatch
import MonitorWork

/-! A script constructor and its local obligations at the public controller. -/
namespace Frodo.Security.SeedOnly.Prep
open QuantumPuncture QuantumPuncture.Rewind RewindAmplify
open QuantumDecapInstrument.Sequence GHS5
open QuantumSparseStorage.SlotGates (Address)
open QuantumSparseHadamard Assembly PrivateCoins
open Frodo.KEM (Profile)
open Figure5Expansion
open scoped Classical
noncomputable section
set_option maxHeartbeats 190000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5500
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
variable {p : Profile} {M Z Y : Type} [Fintype M] [Nonempty M] [Fintype Z] [Fintype Y]
  {n B a b : ℕ}

attribute [local instance 2000] Classical.typeDecidableEq

def script (src : Shared.Circuit p Z) (z : Z)
    (f : Program p (Wires M Z Y B a b n))
    (cells : List (Assembly.Cell p (Wires M Z Y B a b n)))
    (decide : Program p (Wires M Z Y B a b n)) (event : Finset (Wires M Z Y B a b n)) :
    Assembly.Script p (Wires M Z Y B a b n) :=
  ⟨initial M Y B a b n z, prepare src f, cells, decide, event⟩

section Work
variable (src : Shared.Circuit p Z) (z : Z) (f : Program p (Wires M Z Y B a b n))
    (cells : List (Assembly.Cell p (Wires M Z Y B a b n)))
    (decide : Program p (Wires M Z Y B a b n)) (event : Finset (Wires M Z Y B a b n))

theorem prepare_weighted (v x y : ℕ) :
    (prepare src f).weighted v x y = src.charge x y + f.weighted v x y := by
  rw [prepare,Program.weighted,Program.weighted,prefix_charge]

theorem script_cost (t v x y : ℕ) :
    ((script src z f cells decide event).compile t).program.weighted v x y =
      src.charge x y + f.weighted v x y +
        2*((cells.map (Assembly.Cell.cost v x y)).sum + decide.weighted v x y) +
        (2*cells.length + 4)*y := by
  rw [Assembly.Script.compile_cost]
  simp only [script,prepare_weighted]

theorem script_small {r : ℕ} (boot : src.charge 1 1 + f.leaves ≤ r)
    (dec : decide.leaves ≤ r)
    (steps : ∀ a ∈ cells, a.before.leaves ≤ r ∧ a.test.leaves ≤ r ∧ a.oracle.leaves ≤ r) :
    (script src z f cells decide event).Small r := by
  refine ⟨?_,dec,steps⟩
  change (prepare src f).weighted 1 1 1 ≤ r
  rw [prepare_weighted]
  exact boot

end Work
attribute [-instance] Classical.typeDecidableEq

omit [Nonempty M] in
private theorem wires_bits_standard :
    Storage.bits (Wires M Z Y B a b n) ≤
      Storage.bits M + (Storage.bits Z + (B+2)*(a+b+2)) + n * Storage.bits (Y ⊕ M) := by
  apply Nat.clog_le_of_le_pow
  have h := SparseDB.packed_card Unit M Z (Y ⊕ M) n B a b
  simp only [SparseDB.Packed,Fintype.card_prod,Fintype.card_unit,Nat.one_mul] at h
  refine h.le.trans ?_
  rw [pow_add,pow_add,pow_add,mul_comm n,pow_mul 2 (Storage.bits (Y ⊕ M))]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) le_rfl))
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

private theorem bits_unique (I : Type) (x y : Fintype I) :
    @Storage.bits I x = @Storage.bits I y := by rw [Subsingleton.elim x y]

omit [Nonempty M] in
theorem wires_bits [fi : Fintype (Wires M Z Y B a b n)] :
    @Storage.bits _ fi ≤
      Storage.bits M + (Storage.bits Z + (B+2)*(a+b+2)) + n * Storage.bits (Y ⊕ M) :=
  (bits_unique _ fi _).trans_le (wires_bits_standard (B:=B) (a:=a) (b:=b) (n:=n))

open Simulation

theorem wires_preservation {M Z Y : ℕ → Type}
    [∀ j, Fintype (M j)] [∀ j, Fintype (Z j)] [∀ j, Fintype (Y j)]
    {n B a b : ℕ → ℕ}
    [fi : ∀ j, Fintype (Wires (M j) (Z j) (Y j) (B j) (a j) (b j) (n j))]
    (hm : Poly fun j => Storage.bits (M j)) (hz : Poly fun j => Storage.bits (Z j))
    (hy : Poly fun j => Storage.bits (Y j ⊕ M j))
    (hn : Poly n) (hB : Poly B) (ha : Poly a) (hb : Poly b) :
    Poly (fun j => @Storage.bits _ (fi j)) := by
  have cells := (hB.add (Poly.const 2)).mul ((ha.add hb).add (Poly.const 2))
  exact ((hm.add (hz.add cells)).add (hn.mul hy)).of_le fun _ => wires_bits

section
attribute [local instance 2000] Classical.typeDecidableEq

theorem script_bound (src : Shared.Circuit p Z) (z : Z) (f : Program p (Wires M Z Y B a b n))
    (cells : List (Assembly.Cell p (Wires M Z Y B a b n)))
    (decide : Program p (Wires M Z Y B a b n)) (event : Finset (Wires M Z Y B a b n))
    (base : Budget) (r t : ℕ) (len : cells.length = t)
    (boot : src.charge 1 1 + f.leaves ≤ r) (dec : decide.leaves ≤ r)
    (steps : ∀ a ∈ cells, a.before.leaves ≤ r ∧ a.test.leaves ≤ r ∧ a.oracle.leaves ≤ r) :
    Wire.BoundedMonitor (budget base t r
      (Storage.bits M + (Storage.bits Z + (B+2)*(a+b+2)) + n * Storage.bits (Y ⊕ M)))
      ((script src z f cells decide event).compile t) :=
  Assembly.Script.bounded _ _ _ _ len (script_small src z f cells decide event boot dec steps)
    wires_bits
end

variable {D S C R : Type} {u c : ℕ}
  [Fintype D] [Fintype S] [LinearOrder (D × M × S)] [Fintype C] [Fintype R] [Nonempty R]
local notation "Cells" => D × M × S
local notation "Record" => Z ⊕ Option (D × M × S)
attribute [local instance 2000] Classical.typeDecidableEq

theorem packed_compatible (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (A : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired A) {q d : ℕ} (cap : Bounded A Finset.univ q q d)
    (s : Slot u c → S) (coins : Exchange.Coins (Slot u c) D M S C) (ct : Slot u c → C)
    (cx : Address Cells a) (e : R ≃ Word b) (src : Shared.Circuit p Z)
    (f : Program p (Wires M Z Record B a b (Transport.height A)))
    (h : Tape p) (T : Table p) (z : Z) (init : prepared (src.run T) z = ψ)
    (go : let V := Transport.context pk fb enc pad s coins ct
          ImplementsGate (packedLayout cx e B (Transport.height A))
            (first (Transport.realize V A []) (Transport.fits V paired [] cap le_rfl))
            (gate h T f))
    (cells : List (Assembly.Cell p (Wires M Z Record B a b (Transport.height A))))
    (decide : Program p (Wires M Z Record B a b (Transport.height A)))
    (event : Finset (Wires M Z Record B a b (Transport.height A))) (m : Slot u c → M) :
    let P := (Transport.controller pk fb enc pad A ψ unit paired cap s coins ct).plan
    let E := packedLayout (M:=M) (Z:=Z) (Y:=Record ⊕ M) cx e B (Transport.height A)
    List.Forall₂ (Matches E h T m) P.probes cells →
    Detects E P.event (gate h T decide) event →
    Compatible E h T m P (script src z f cells decide event) := by
  intro P E probes decision
  exact ⟨packed_controller pk fb enc pad A ψ unit paired cap s coins ct cx e src f h T z init go,
    probes, decision⟩

end
end Frodo.Security.SeedOnly.Prep
