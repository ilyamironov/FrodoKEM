import StructPortPayload

/-! Exactly one Toffoli per seed bit. The all-zero data encoding of an
absent cell leaves the response untouched without another control. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
open QuantumPuncture QuantumSparseHadamard Structural.Control
open Frodo.KEM (Profile)
open Figure5Profile Figure5Expansion PrivateCoins Rewind Assembly MatrixOracle.Fetch
open QuantumDecapInstrument.Sequence
open private QuantumDecapInstrument.Sequence.update from SecurityProofs.Quantum.DecapCircuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {X R Z : Type} {n b : ℕ} {p : Profile} {a : Wires b n}

structure Answer (a : Wires b n) where
  dst : Fin b → Fin n
  control : Fin n
  inj : Function.Injective dst
  distinct : ∀ j, control ≠ dst j
  separate : ∀ i j, a.bit i ≠ dst j
  disjoint : ∀ j, control ≠ a.bit j

variable (d : Answer a) {h : Tape p} {T : Table p}

def Out (x y : Register p n) (js : List (Fin b)) : Prop :=
  x.1 = y.1 ∧ (∀ i, (∀ j, i ≠ d.dst j) → x.2 i = y.2 i) ∧
  ∀ i, y.2 (d.dst i) = (x.2 (d.dst i) ^^
    (if i ∈ js then x.2 d.control && x.2 (a.bit i) else false))

def bitOps (p : Profile) (js : List (Fin b)) : List (Op p n) :=
  js.map (fun j => .localGate (.ccx d.control (a.bit j) (d.dst j)))

theorem bitOps_ok (js : List (Fin b)) (nd : js.Nodup) (x y : Register p n)
    (action : Out d x y js) : Pull h T (bitOps d p js) x y := by
  induction js generalizing x with
  | nil =>
    have eq : x = y := by
      refine Prod.ext action.1 ?_
      funext k
      by_cases loc : ∃ j, k = d.dst j
      · obtain ⟨j,rfl⟩ := loc
        simpa using (action.2.2 j).symm
      exact action.2.1 k (not_exists.mp loc)
    subst y; intro s; rfl
  | cons j js ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    let v := x.2 d.control && x.2 (a.bit j)
    let z : Register p n := (x.1,Physical.HeaderGate.put x.2 (d.dst j) v)
    have first : Pull h T [.localGate (.ccx d.control (a.bit j) (d.dst j))] x z :=
      Physical.HeaderGate.Runs.pull (Physical.HeaderGate.ccx x.1 x.2
        (d.distinct j) (d.separate j j) (d.disjoint j))
    have stable (k : Fin n) (ne : k ≠ d.dst j) : z.2 k = x.2 k :=
      Physical.HeaderGate.other _ _ ne
    have rest : Out d z y js := by
      refine ⟨action.1,fun k off => (stable k (off j)).trans (action.2.1 _ off),?_⟩
      intro i
      rw [action.2.2,stable _ (d.distinct _),stable _ (d.separate _ _)]
      by_cases e : i = j
      · subst i; simp [z,v,fresh]
      rw [stable _ (fun er => e (d.inj er))]
      simp [e]
    exact first.next (ih nd z rest)

def controlledXor (p : Profile) := bitOps d p (List.finRange b)

theorem xor_length (p : Profile) : (controlledXor d p).length = b := by
  simp [controlledXor,bitOps]

theorem xor_ok (x y : Register p n)
    (hdr : x.1 = y.1) (same : ∀ i, (∀ j, i ≠ d.dst j) → x.2 i = y.2 i)
    (target : ∀ i, y.2 (d.dst i) = (x.2 (d.dst i) ^^ (x.2 d.control && x.2 (a.bit i)))) :
    Pull h T (controlledXor d p) x y := by
  exact bitOps_ok d _ (List.nodup_finRange _) x y ⟨hdr,same,by simpa using target⟩

theorem xor_writes (P : Port X R Z) (e : R ≃ Word b) (E : Z → Option (Word b) → Register p n)
    (layout : ∀ z, Layout a (E z))
    (hdr : ∀ z y, (E z (some (e y))).1 = (E (P.write y z) (some (e y))).1)
    (same : ∀ z y i, (∀ j, i ≠ d.dst j) →
      (E z (some (e y))).2 i = (E (P.write y z) (some (e y))).2 i)
    (target : ∀ z y i, (E (P.write y z) (some (e y))).2 (d.dst i) =
      ((E z (some (e y))).2 (d.dst i) ^^ ((E z (some (e y))).2 d.control && digits (e y) i))) :
    Writes P e h T (controlledXor d p) E := by
  intro z i
  cases i with
  | none =>
    apply xor_ok d _ _ rfl (fun _ _ => rfl)
    intro j
    have z0 : (E z none).2 (a.bit j) = false := by
      rw [(layout z).empty]
      exact (Physical.HeaderGate.other _ _ (a.apart.tf j).symm).trans
        (((layout z).data.get (zero b) j).trans (congrFun (digits_zero b) j))
    change (E z none).2 _ = ((E z none).2 _ ^^ ((E z none).2 _ && (E z none).2 _))
    simp [z0]
  | some i =>
    obtain ⟨y,rfl⟩ := e.surjective i
    rw [Option.map_some,Equiv.symm_apply_apply]
    obtain ⟨u,rfl⟩ := (P.write y).surjective z
    change Pull h T _ (E ((P.write y).symm (P.write y u)) _) _
    rw [Equiv.symm_apply_apply]
    apply xor_ok d _ _ (hdr u y) (same u y)
    intro j
    have f : (E u (some (e y))).2 (a.bit j) = digits (e y) j := (layout u).data.get _ _
    rw [target,f]

end
end Frodo.Security.SeedOnly.UniformGate.StructPort.Cell
