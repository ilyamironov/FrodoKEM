import RouteReadLocal
import PhysLayoutInit
import PhysSuffix

/-! Complete staged sparse G₂ read for arbitrary work width and any
superposition of all three tags. The finite-size corollary uses one
slot per address. The path-bounded version needs only q+2 slots. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumSparseStorage.SlotGates QuantumSparseHadamard
open Frodo.KEM (Profile)
open PrivateCoins Rewind Assembly QuantumChallengeCell
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a q : ℕ}

open QuantumSparseStorage (encode asTable sparseRead encode_update split_workspace SparseKet)
open Figure5MeasuredCompiler (compressedRead_sum)
open SparseDB (weight Within)
open Source (Wires)
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local notation "D" => DB (Derive p) (Seed p)
local notation "I" => Wires p w × D
variable (h : Tape p) (T : Table p) (q : ℕ) (cx : Address (Derive p) a)

open Physical.Suffix
variable {k : ℕ}

def first (n k : ℕ) : Fin n ↪ Fin (n+k) := ⟨Fin.castAdd k,fun _ _ h => by simpa using h⟩

def preserve (p : Profile) (w : ℕ) : Tail p w ↪ Bits (Figure5LimitedEncoding.bits p + (w+1)) :=
  pair (privateAddr p) (Function.Embedding.refl _)

def side {J : Type} (n : ℕ) (e : J ↪ Bits k) (j : J) : Bits (n+k) :=
  concat (fun _ => false,e j)

theorem split_side {J : Type} {n : ℕ} (e : J ↪ Bits k) {j j' : J}
    {x y : Register p n}
    (eq : Placement.put (first n k) (side n e j) x =
      Placement.put (first n k) (side n e j') y) : j = j' ∧ x = y := by
  have same : j = j' := by
    apply e.injective
    funext i
    have r := congrFun (congrArg Prod.snd eq) (Fin.natAdd n i)
    have away : ∀ u, first n k u ≠ Fin.natAdd n i := fun u => ne u i
    rw [Placement.outside _ _ _ _ away, Placement.outside _ _ _ _ away] at r
    simpa only [side,high] using r
  subst j'
  exact ⟨rfl,Placement.put_injective _ _ eq⟩

abbrev width (p : Profile) (w a q : ℕ) :=
  bankSize p q a + (Figure5LimitedEncoding.bits p + (w+1))

def layout (w : ℕ) : Layout (weight (Z:=Wires p w) (X:=Derive p) (R:=Seed p)) (q+2)
    (Register p (width p w a q)) where
  label := placed q cx (first _ _) (side _ (preserve p w))
  faithful := by
    intro i j hi hj eq
    obtain ⟨t,e⟩ := split_side (preserve p w) eq
    obtain ⟨z,d⟩ := Route.live_inj q (tag p) cx (coding p) hi hj e
    exact Prod.ext (recover i.1 j.1 z t)
      (Function.LeftInverse.injective QuantumSparseStorage.decode_encode d)

def program (p : Profile) (w a q : ℕ) : List (Op p (width p w a q)) :=
  ops (p:=p) (q:=q) (a:=a) (first _ _)

theorem query (u : State I) (hu : Within weight q u) :
    gate h T (block (program p w a q)) ((layout q cx w).pack u) =
      (layout q cx w).pack (Frame.gRead (sourcePort h w) u) := by
  have hu' : Within weight (q+2) u := fun i hi => hu i (by omega)
  refine Routed.pack_eq (layout q cx w) ((SparseDB.read_band _).go q u hu) ?_ ?_
  · rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    exact (layout q cx w).norm hu'
  rintro ⟨x,d⟩ hd
  exact local_read h T q cx (first _ _) (side _ (preserve p w)) u _
    ((layout q cx w).at_label hu') x d hd

theorem count (x : I) : weight x ≤ Fintype.card (Derive p) := by
  change (QuantumSparseStorage.rows x.2).length ≤ _
  rw [QuantumSparseStorage.rows_length]
  exact Finset.card_le_univ _

theorem finite (p : Profile) [LinearOrder (Derive p)] (w : ℕ) :
    ∃ n, ∃ E : Source.Wires p w × DB (Derive p) (Seed p) ↪ Register p n,
    ∃ xs : List (Op p n), ∀ (h : Tape p) (T : Table p),
      Physical.HeaderGate.Along E (Frame.gRead (sourcePort h w)) (gate h T (block xs)) := by
  let q := Fintype.card (Derive p)
  let c := Physical.canonical p
  let l := layout q c w
  refine ⟨_,⟨l.label,?_⟩,program p w _ q,?_⟩
  · intro i j
    exact l.faithful i j ((count _).trans (Nat.le_add_right _ _))
      ((count _).trans (Nat.le_add_right _ _))
  · rintro t U s v eq ⟨x,d⟩
    exact local_read t U q c (first _ _) (side _ (preserve p w)) s v
      (fun i _ => eq i) x d ((count _).trans (Nat.le_succ q))

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Measured
