import PrepController
import MonitorLogic

/-! Prepare the bounded controller directly, with an all-zero slot bank.
Packing is used only to state the simulation identity. -/
namespace Frodo.Security.SeedOnly.Prep
open QuantumPuncture QuantumPuncture.Rewind QuantumChallengeCell RewindAmplify
open QuantumSparseStorage QuantumSparseStorage.SlotGates QuantumSparseHadamard
open SparseDB Assembly PrivateCoins
open Frodo.KEM (Profile)
open Figure5Expansion
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5500
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
variable {p : Profile} {I J K M Y H Z D : Type} [Fintype I] [Fintype K] [Fintype M]
  [Fintype Y] [Fintype Z] [Fintype D]
  {msg : H → J → M} {n q k : ℕ}
attribute [local instance 2000] Classical.typeDecidableEq

theorem blank_expand (m : M) (d : D) (ψ : State Z) (y : Y) (n : ℕ) :
    Control.blank y (Branch.put m (bankState d ψ)) n =
      ∑ z : Z, EuclideanSpace.single (start y (m,z,d) n) (ψ z) := by
  induction n with
  | zero =>
    change Branch.put m (bankState d ψ) = ∑ z : Z, EuclideanSpace.single (m,z,d) (ψ z)
    ext ⟨m',z',d'⟩
    by_cases hm : m' = m <;> by_cases hd : d' = d <;>
      simp [Branch.put,bankState,Pi.single_apply,hm,hd]
  | succ n ih =>
    rw [Control.blank_succ,ih]
    change Control.wrap y _ = ∑ z : Z, EuclideanSpace.single (y,start y (m,z,d) n) (ψ z)
    ext ⟨y',v⟩
    by_cases hy : y' = y <;> simp [Control.wrap,Pi.single_apply,hy]

theorem pack_sum {w : I → ℕ} {B : ℕ} (e : Layout w B K) (f : Z → State I) :
    e.pack (∑ z, f z) = ∑ z, e.pack (f z) := by
  ext i
  simp [Layout.pack]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_irrel]

theorem map_start (f : I → K) (y : Y) (i : I) (n : ℕ) :
    mapSpace Y f n (start y i n) = start y (f i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Prod.mk y) ih

variable {X R : Type} [LinearOrder X] [Fintype X] [Fintype R] [Nonempty R]
  {a b : ℕ} (cx : Address X a) (e : R ≃ Word b) (B : ℕ)

theorem empty_packed :
    packed (B+2) cx (code e) (encode (fun _ => none : DB X R)) = fun _ => false := by
  rw [encode_empty]
  funext i
  simp only [packed,empty,List.getElem?_nil]
  rcases i with ⟨_,_|(k|k)⟩ <;> rfl

theorem pack_blank (m : M) (y : Y) (ψ : State Z) (n : ℕ) :
    (packedLayout cx e B n).pack (Control.blank y (Branch.put m (emptyInit ψ)) n) =
      Control.blank y (Branch.put m (bankState (fun _ => false) ψ)) n := by
  rw [← bank_empty,blank_expand]
  erw [blank_expand m (fun _ => none : DB X R) ψ y n,pack_sum]
  apply Finset.sum_congr rfl
  intro z _
  erw [Layout.single]
  change EuclideanSpace.single
    (mapSpace Y (packBase cx e B) n (start y (m,z,(fun _ => none : DB X R)) n)) (ψ z) = _
  rw [map_start]
  simp only [packBase,empty_packed]

variable [Nonempty M]

abbrev Wires (M Z Y : Type) (B a b n : ℕ) :=
  Control.Space (M × Z × (TableBits (B+2) a b → Bool)) (Y ⊕ M) n

def initial (M Y : Type) [Nonempty M] (B a b n : ℕ) (z : Z) : Wires M Z Y B a b n :=
  start (Sum.inr (Classical.arbitrary M) : Y ⊕ M) (Classical.arbitrary M,z,fun _ => false) n

variable {B : ℕ}
  (src : Shared.Circuit p Z) (f : Program p (Wires M Z Y B a b n))

def prepare : Program p (Wires M Z Y B a b n) :=
  .seq (.block (setup M (TableBits (B+2) a b → Bool) (Y ⊕ M) n src)) f

theorem prepare_charge (h : Tape p) (x y : ℕ) :
    ((prepare src f).lower h).charge x y = src.charge x y + (f.lower h).charge x y := by
  rw [prepare, Program.lower, Program.lower, Shared.Circuit.charge,prefix_charge]

theorem prepare_cost (h : Tape p) :
    ((prepare src f).lower h).queries = src.queries + (f.lower h).queries ∧
    ((prepare src f).lower h).locals = src.locals + (f.lower h).locals ∧
    (prepare src f).calls = f.calls :=
  ⟨prepare_charge src f h 1 0, prepare_charge src f h 0 1, Nat.zero_add _⟩

theorem packed_input (t : Branch.Tree (Z × DB X R) J M Y H msg) (fit : t.Fits n q k)
    (ψ : State Z) (unit : ‖emptyInit (X:=X) (Y:=R) ψ‖ = 1)
    (h : Tape p) (T : Table p) (z : Z) (init : prepared (src.run T) z = ψ)
    (go : ImplementsGate (packedLayout cx e B n) (first t fit) ((f.lower h).run T)) :
    prepared (((prepare src f).lower h).run T) (initial M Y B a b n z) =
      (packedLayout cx e B n).pack (Branch.compile t fit (emptyInit ψ) unit).plan.input := by
  rw [branch_input]
  change ((f.lower h).run T)
    (prepared ((setup M (TableBits (B+2) a b → Bool) (Y ⊕ M) n src).run T)
      (start (Sum.inr (Classical.arbitrary M) : Y ⊕ M) (Classical.arbitrary M,z,fun _ => false) n)) = _
  rw [prefix_prepared,init,← pack_blank cx e B]
  apply go
  apply live_mono _ (Nat.zero_le B)
  apply blank_within
  rintro ⟨m,i⟩ hi
  change (if m = Classical.arbitrary M then emptyInit ψ i else 0) = 0
  split
  · exact empty_within ψ i hi
  · rfl

attribute [-instance] Classical.typeDecidableEq
section
open QuantumDecapInstrument.Sequence GHS5
variable {S C : Type} {u c : ℕ}
  [Fintype S] [LinearOrder (D × M × S)] [Fintype C]
local notation "Cells" => D × M × S
local notation "Record" => Z ⊕ Option (D × M × S)
attribute [local instance 2000] Classical.typeDecidableEq

theorem packed_controller (pk : Fin u → D) (fb : Fin u → M) (enc : D → M → R → C)
    (pad : M → Equiv.Perm M)
    (A : Code u c D M S R C M Z) (ψ : State Z) (unit : ‖ψ‖ = 1)
    (paired : Transport.Paired A) {q d : ℕ} (cap : Bounded A Finset.univ q q d)
    (s : GHS5.Slot u c → S) (coins : Exchange.Coins (GHS5.Slot u c) D M S C) (ct : GHS5.Slot u c → C)
    (cx : Address Cells a) (e : R ≃ Word b) (src : Shared.Circuit p Z)
    (f : Program p (Wires M Z Record B a b (Transport.height A)))
    (h : Tape p) (T : Table p) (z : Z) (init : prepared (src.run T) z = ψ)
    (go : let V := Transport.context pk fb enc pad s coins ct
          ImplementsGate (packedLayout cx e B (Transport.height A))
            (first (Transport.realize V A []) (Transport.fits V paired [] cap le_rfl))
            ((f.lower h).run T)) :
    prepared (((prepare src f).lower h).run T) (initial M Record B a b (Transport.height A) z) =
      (packedLayout cx e B (Transport.height A)).pack
        (Transport.controller pk fb enc pad A ψ unit paired cap s coins ct).plan.input := by
  unfold Transport.controller
  exact packed_input cx e src f _ _ ψ _ h T z init go

end
end
end Frodo.Security.SeedOnly.Prep
