import RouteEmbedWork

/-! Each ordinary command, including a shared expansion call, acts on
the live wires of the same sparse layout at arbitrary history depth. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.CommandGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Control
open Frodo.KEM (Profile)
open Source.Translate HeaderGate
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 190000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w a H d q k : ℕ}

def bank (p : Profile) (w a q H : ℕ) (m : Scratch (spill p) k) :
    Scratch (spill p) (extra p w a q H k + 1) where
  toFun i := Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (8*p.secBytes)
    (Fin.natAdd (tableWidth p a q) (Fin.natAdd (H*entryWidth p w) (m i)))))
  inj' := by intro i j eq; simpa [m.injective.eq_iff] using eq

theorem bank_clean (m : Scratch (spill p) k) (m₀ v : Field p)
    (t : TableWire p a q → Bool) (ys : Bits (H * entryWidth p w)) :
    clean (bank p w a q H m) (extras m₀ v t ys k) := by
  intro i
  change extras m₀ v t ys k (Fin.castAdd 1 (Fin.natAdd 1 (Fin.natAdd (8*p.secBytes)
    (Fin.natAdd (tableWidth p a q) (Fin.natAdd (H*entryWidth p w) (m i)))))) = false
  simp only [extras,Suffix.low,Suffix.high]

def stream (m : Scratch (spill p) k) (g : Cmd p w) (a q H : ℕ) :=
  HeaderGate.lower (bank p w a q H m) g

theorem length_le (m : Scratch (spill p) k) (g : Cmd p w) (a q H : ℕ) :
    (stream m g a q H).length ≤ 17*spill p+15 :=
  lower_size _ _

private theorem local_price {n : ℕ} (l : List (HeaderGate.Atom (Header p) n)) (tariff : ℕ) :
    ((HeaderGate.physical l).map (Op.physical tariff)).sum ≤ l.length * localRate (portWidth p) := by
  induction l with
  | nil => simp [HeaderGate.physical]
  | cons g gs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (Local.price (portWidth p) g.lower).1 ih

theorem physical_le (m : Scratch (spill p) k) (g : Cmd p w) (a q H tariff : ℕ) :
    blockPhysical tariff (stream m g a q H) ≤ (17*spill p+15)*localRate (portWidth p)+1 := by
  have bound := length_le m g a q H
  refine Nat.add_le_add_right (le_trans ?_ (Nat.mul_le_mul_right _ bound)) _
  unfold stream
  cases g with
  | basic g =>
    simp only [HeaderGate.lower,List.map_singleton,List.sum_singleton,List.length_singleton,one_mul]
    cases g with
    | action g => exact (Local.price _ (g.emit (Header p)
        (fun i => Fin.castAdd (extra p w a q H k+1) (Fin.natAdd (spill p) i)))).1
    | expand => change 1 ≤ localRate _; unfold localRate; omega
  | read | swap =>
    rw [HeaderGate.lower,show ∀ {n : ℕ} (l : List (HeaderGate.Atom (Header p) n)),
        (HeaderGate.physical l).length = l.length from fun _ => List.length_map _]
    exact local_price _ _

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable (t : PrivateCoins.Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q : ℕ) (m : Scratch (spill p) k)
    (m₀ : Field p) (z : Entry p w) (g : Cmd p w)

def suffix (cx : Address (Derive p) a) (q H k : ℕ) (m₀ : Field p) (z : Entry p w)
    (x : Label p w d) : Bits (extra p w a q H k + 1) :=
  let b := visible _ _ d x
  extras m₀ b.1 (rowBank cx q b.2.2) (records z H x) k

theorem route_label (H k : ℕ) (x : Label p w d) (u : Source.Wires p w) :
    label cx q H k m₀ z (replace d x u) = route (suffix cx q H k m₀ z x) u := by
  have h : Physical.records z H (replace d x u) = Physical.records z H x := by
    funext j
    simp only [Physical.records,history_replace]
  simp only [label,visible_replace,h,suffix,route,Suffix.append]

def work (T : Table p) (g : Cmd p w) (d : ℕ) : Unitary (Label p w d) :=
  liftGate (Entry p w) (QuantumChallengeCell.act (fun _ : Field p => Ports.work (meaning T g))) d

theorem support (d : ℕ) : SparseDB.Band (cost p w d) (work T g d) 0 :=
  SparseDB.lift_band _ (SparseDB.multiplex (fun _ => SparseDB.work_band _)) d

attribute [local irreducible] HeaderGate.lower stream

theorem atom (cap : d ≤ H) :
    Routed.Atom (w:=Source.Translate.width p w + extra p w a q H k)
      (layout cx q H k m₀ z cap) t T (fun x => cost p w d x ≤ q) (fun x => cost p w d x ≤ q)
      (work T g d) (stream m g a q H) := by
  intro x hx
  constructor
  · let r := suffix cx q H k m₀ z x
    have free : clean (bank p w a q H m) r := bank_clean m _ _ _ _
    unfold stream
    have eq := pack_column (layout cx q H k m₀ z cap)
      (replace d x) (route r) (replace_injective x) (route_injective p w r)
      (route_label cx q m₀ z H k x) (meaning T g) (work T g d)
      (Assembly.gate t T (block (HeaderGate.lower (bank p w a q H m) g)))
      (replace_along x (meaning T g)) (lower_ok _ t T r free g) (visible _ _ d x).2.1
    rw [replace_self] at eq
    exact eq
  · intro j hj
    by_contra h
    apply hj
    refine (support T g d).go q _ ?_ j (Nat.lt_of_not_ge h)
    intro l hl
    have ne : l ≠ x := by intro e; subst l; omega
    simp [ne]

end
end Frodo.Security.SeedOnly.UniformGate.Physical.CommandGate
