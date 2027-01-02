import BitRecordSave
import QSelectionGate

/-! The adaptive selection save. The ordered sparse scanner XORs a tagged
address into a temporary word. After the transposition the same scanner
erases it. The comparison can see collisions, holes and padding. -/
namespace Frodo.Security.SeedOnly.UniformGate.BitRecord.Select
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open QuantumChallengeCell QuantumSparseStorage.SlotGates Rewind PrivateCoins Assembly Arithmetic
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8500
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c n a w d k H q : ℕ}

def wireAddress (p : Profile) (x : Derive p) : BitVec (addressWidth p) :=
  QSelected.pack (Physical.address p x)

theorem wire_bit (x : Derive p) (i : Fin (addressWidth p)) :
    (wireAddress p x).getLsbD i = Physical.address p x i := by
  rw [wireAddress,QSelected.pack,Encoding.bit_bitsLE _ i.isLt,dite_eq_left i.isLt]

def rank (p : Profile) (x : Derive p) := (wireAddress p x).toFin

theorem rank_inj (p : Profile) : Function.Injective (rank p) := by
  intro x y eq
  have h := congrArg BitVec.ofFin eq
  simp only [rank,BitVec.ofFin_toFin] at h
  apply (Physical.address p).injective
  funext i
  rw [←wire_bit,←wire_bit,h]

/-- One concrete order makes the sparse and deferred representations
agree by wiring alone. No rank lookup table is used. -/
def wireOrder (p : Profile) : LinearOrder (Derive p) :=
  LinearOrder.lift' (rank p) (rank_inj p)

def direct (p : Profile) : @Address (Derive p) (wireOrder p) (addressWidth p) :=
  letI : LinearOrder (Derive p) := wireOrder p
  ⟨wireAddress p,fun _ _ => rfl⟩

def resultBits (z : Val a → Bool) : Bits (1+a) :=
  concat (fun _ => z (.inl ()),fun i => z (.inr i))

variable [LinearOrder (Derive p)]
variable (cx : Address (Derive p) (addressWidth p))

def Aligned : Prop := ∀ x (i : Fin (addressWidth p)),
  (cx.encode x).getLsbD i = Physical.address p x i

theorem aligned (p : Profile) : @Aligned p (wireOrder p) (direct p) := by
  intro x i; exact wire_bit x i

theorem bridge (hc : Aligned cx) (y : Option (Derive p)) :
    resultBits (value cx.encode y) = selectedBits y := by
  cases y with
  | none => rfl
  | some x =>
    change concat (fun _ => true,fun i => (cx.encode x).getLsbD i) =
      concat (fun _ => true,Physical.address p x)
    rw [show (fun i : Fin (addressWidth p) => (cx.encode x).getLsbD i) =
      Physical.address p x from funext (hc x)]

local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

variable [NeZero u]
variable (base : Ietf.Primitives) (T : Table p) (keys : Fin u → Pub p)
  (g : G₁ p) (fb : Fin u → Field p) (salt : GHS5.Slot u c → Salt p)
  (coins : Shared.Coins p u c) (body : GHS5.Slot u c → Body p)
  (j : Fin u) (ct : Body p) (s : Salt p)

local notation "V" => QSelected.view base T keys g fb salt coins body

def scan (fee n : ℕ) (db : DB (Derive p) (Seed p)) :=
  QSelected.run base T keys (g ∘ keys) (Owner.hot j) ct s cx fee n
    (QuantumSparseStorage.encode db).val

theorem scans (hc : Aligned cx) (fee n : ℕ) {Z : Type} [Fintype Z] (z : Z)
    (db : DB (Derive p) (Seed p)) (cap : (QuantumSparseStorage.encode db).val.length ≤ n+2) :
    let f := scan cx base T keys g j ct s fee n db
    let first := f (fun _ => false)
    let last := f first.answer
    let selected := Transport.select V j ct s (z,db)
    resultBits first.answer = selectedBits selected ∧
    first = ⟨value cx.encode selected,List.replicate (n+2) (false,false),QSelected.emptyKey p,
      QSelected.zero _,PortGate.blank _,QSelected.gates p u (addressWidth p) n fee⟩ ∧
    last = ⟨fun _ => false,List.replicate (n+2) (false,false),QSelected.emptyKey p,
      QSelected.zero _,PortGate.blank _,QSelected.gates p u (addressWidth p) n fee⟩ := by
  intro f first last selected
  have eq (dst : Val (addressWidth p) → Bool) :=
    QSelected.first base T keys g fb salt coins body j ct s cx fee z n db cap dst
  dsimp only at eq
  simp only [last,first,f,scan,eq,Bool.false_xor,Bool.xor_self,bridge cx hc,selected,and_self]

/-- Physical record stage for the first scan's answer. The table and the
rest of the source register may be entangled spectators. The following
scan in `scans` clears the temporary answer without touching the record. -/
theorem pull (hc : Aligned cx) (fee q : ℕ) (m₀ : Field p) (h : Tape p)
    (i : Fin d) (cap : d ≤ H) (x : Physical.Label p w d) (live : Physical.cost p w d x ≤ q+2)
    (hk : aux (Physical.entryWidth p w) ≤ k) (r : Header p) (src : Bits n) (c₀ : Bits 1)
    (tab : Bits a) (ψ : State (Register p (capacity n (1+addressWidth p) a H
      (Physical.entryWidth p w) k))) :
    let v := Control.visible _ _ d x
    let out : Physical.Base p w → Physical.Entry p w :=
      fun l => .inl (.inr (Transport.select V j ct s l.2))
    let z : Physical.Entry p w := .inr m₀
    let y := Physical.HistoryGate.savePerm z out d i x
    let ans := resultBits ((scan cx base T keys g j ct s fee q v.2.2 (fun _ => false)).answer)
    gate h T (block (mounted p n a (selectionFormat m₀ w) (Fin.castLE cap i) hk)) ψ
      (bank r src c₀ ans tab (history m₀ H y) k) =
      ψ (bank r src c₀ ans tab (history m₀ H x) k) := by
  intro v out z y ans
  have he := (scans cx base T keys g fb salt coins body j ct s hc fee q v.2.1 v.2.2 live).1
  have ok := mounted_pull h T r src c₀ ans tab (selectionFormat m₀ w) (Fin.castLE cap i)
    (history m₀ H x) hk ψ
  have upd := update_history m₀ i cap x out (selectionFormat m₀ w) ans
    ((congrArg (render (selectionFormat m₀ w)) he).trans (selection_exact m₀ w _))
  dsimp only at upd ok
  rw [←upd] at ok
  exact ok

/-- Additional costs per shared expansion query beyond the included unit.
The generator price is for one reversible AES block or SHAKE row call.
The formulas count two scans and one transposition. -/
def charged (p : Profile) (users slots record gen extra : ℕ) :=
  2*QSelected.gates p users (addressWidth p) slots gen +
  8*(slots+2)*extra + (gateBound record+1)

theorem primitive_prices (p : Profile) (users slots record gen extra : ℕ) :
    charged p users slots record gen extra =
      2*QSelected.gates p users (addressWidth p) slots 0 +
      32*(slots+2)*genCalls p*gen + 8*(slots+2)*extra + (gateBound record+1) := by
  unfold charged QSelected.gates QExtract.work QExtract.price compareGates encryptGates loadGates
  ring

/-- The same scan space can be reused. The formula includes the sparse
table and the tagged temporary answer. Public input banks, records and
wire-routing costs are external to this local bound. -/
theorem scratch_bits (p : Profile) (users slots record : ℕ) :
    QSelected.bits p users (addressWidth p) slots + aux record =
      (slots+2)*(addressWidth p+8*p.seedSEBytes+2) +
      (addressWidth p+1) + QSelected.scratch p users slots + (12*record+12) := by
  rw [QSelected.space,aux_eq]

end
end Frodo.Security.SeedOnly.UniformGate.BitRecord.Select
