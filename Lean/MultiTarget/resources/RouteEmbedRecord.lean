import RouteEmbedBank

/-! Recording on any selected history cell of the shared physical layout.
The claim holds on dirty records and for arbitrary ambient input states. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open QuantumChallengeCell QuantumSparseStorage.SlotGates Simulation
open Frodo.KEM (Profile)
open Source.Adaptive.Observation HeaderGate
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 88000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
attribute [local irreducible] Record.atoms
variable {p : Profile} {w a H d q k e n : ℕ}

section AnyBank
variable (t : PrivateCoins.Tape p) (T : Table p)
    (a b : ℕ) (m : Scratch e k) (v₀ : Bits e) (out : Bool → Bits e)
    (target : Fin n) (i : Fin H)

def circuit (p : Profile) : List (Op p (size n a b H e k)) :=
  Placement.lift (route a b target i e k)
    ((Record.atoms m v₀ out (0 : Fin 1)).map (Record.emit p))

theorem pull_frame (hdr : Header p) (x : Bits n) (c : Bits 1) (y : Bits a) (z : Bits b)
    (v v' : Fin H → Bits e) (s : Bits k) (free : clean m s)
    (at_i : v' i = Equiv.swap v₀ (out (x target)) (v i))
    (same : ∀ j, j ≠ i → v' j = v j) (ψ : State (Register p (size n a b H e k))) :
    Assembly.gate t T (block (circuit a b m v₀ out target i p))
      ψ (hdr,frame a b x c y z v' s) = ψ (hdr,frame a b x c y z v s) := by
  unfold circuit
  let f := route a b target i e k
  let r := frame a b x c y z v s
  let φ : State (Register p ((e+1)+k)) := WithLp.toLp 2 fun l => ψ (Placement.put f r l)
  let u : Bits 1 := fun _ => x target
  have localEq := Record.record_pull t T m v₀ out (0 : Fin 1) s free hdr (v i) u φ
  have lifted := Placement.along t T f r
    ((Record.atoms m v₀ out (0 : Fin 1)).map (Record.emit p)) φ ψ (fun _ => rfl)
      (hdr, packed (v' i) u s)
  have p₁ : Placement.put f r (hdr, packed (v' i) u s) = (hdr,frame a b x c y z v' s) :=
    place a b target i hdr x c y z v v' s same
  have p₀ : Placement.put f r (hdr, packed (v i) u s) = (hdr,frame a b x c y z v s) :=
    place a b target i hdr x c y z v v s (fun _ _ => rfl)
  rw [p₁,at_i] at lifted
  refine Eq.trans lifted ?_
  refine Eq.trans localEq ?_
  exact congrArg (fun l => ψ l) p₀

end AnyBank

variable [LinearOrder (Derive p)] (t : PrivateCoins.Tape p) (T : Table p)
    (cx : Address (Derive p) a) (q : ℕ)
    (m : Scratch (entryWidth p w) k) (m₀ : Field p) (z : Entry p w)
    (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) (i : Fin H)

def stream (a q : ℕ) (m : Scratch (entryWidth p w) k) (z : Entry p w)
    (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) (i : Fin H) :
    List (Op p (Source.Translate.width p w + (extra p w a q H k + 1))) :=
  circuit (8*p.secBytes) (tableWidth p a q) m (Record.Sparse.entry z z)
    (Record.Sparse.entry z ∘ out) target i p

theorem length_le (a q : ℕ) (m : Scratch (entryWidth p w) k) (z : Entry p w)
    (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) (i : Fin H) :
    (stream a q m z out target i).length ≤ 34*entryWidth p w + 32 := by
  rw [stream,circuit,Placement.length_lift,List.length_map]
  exact Record.atom_bound _ _ _ _

theorem physical_le (a q : ℕ) (m : Scratch (entryWidth p w) k) (z : Entry p w)
    (out : Bool → Entry p w) (target : Fin (Source.Translate.width p w)) (i : Fin H)
    (tariff : ℕ) :
    blockPhysical tariff (stream a q m z out target i) ≤ 34*entryWidth p w + 33 := by
  rw [stream,circuit,Placement.physical_lift]
  exact Record.price _ _ _ _ _ _

theorem pull (x y : Label p w d)
    (vis : Control.visible _ _ d y = Control.visible _ _ d x)
    (at_i : history z d y i = @Equiv.swap _ (Classical.typeDecidableEq _) z
      (out ((Source.Translate.reorder p w (Control.visible _ _ d x).2.1).2 target))
      (history z d x i))
    (elsewhere : ∀ j : Fin H, j ≠ i → history z d y j = history z d x j)
    (ψ : State (Register p (Source.Translate.width p w + (extra p w a q H k + 1)))) :
    Assembly.gate t T (block (stream a q m z out target i)) ψ (label cx q H k m₀ z y) =
      ψ (label cx q H k m₀ z x) := by
  let F := Control.visible (Base p w) (Entry p w) d x
  let X := Source.Translate.reorder p w F.2.1
  let E := Record.Sparse.entry z
  let V (b : Label p w d) (j : Fin H) := E (history z d b j)
  let tab : Bits (tableWidth p a q) := fun j =>
    rowBank cx q F.2.2 ((tableIndex q a _).symm j)
  simp only [stream,label,vis]
  refine pull_frame t T (8*p.secBytes) (tableWidth p a q) m (E z) (E ∘ out) target i
    X.1 X.2 (fun _ => decide (F.1 ≠ m₀)) (offset (bytes _ m₀) (bytes _ F.1))
      tab (V x) (V y) (fun _ => false) (fun _ => rfl) ?_ ?_ ψ
  · simp only [V,at_i,Function.comp_apply,Record.mapped]
    rfl
  · intro j hj
    exact congrArg E (elsewhere j hj)

attribute [local irreducible] stream
local instance (priority := 2000) {n : ℕ} : DecidableEq (Register p n) := Classical.typeDecidableEq _

theorem column (x y : Label p w d)
    (vis : Control.visible _ _ d y = Control.visible _ _ d x)
    (at_i : history z d y i = @Equiv.swap _ (Classical.typeDecidableEq _) z
      (out ((Source.Translate.reorder p w (Control.visible _ _ d x).2.1).2 target))
      (history z d x i))
    (elsewhere : ∀ j : Fin H, j ≠ i → history z d y j = history z d x j)
    (c : ℂ) :
    Assembly.gate t T (block (stream a q m z out target i))
      (EuclideanSpace.single (label cx q H k m₀ z x) c) =
      EuclideanSpace.single (label cx q H k m₀ z y) c :=
  Record.column_of_pull (Assembly.gate t T (block (stream a q m z out target i))) (label cx q H k m₀ z x) (label cx q H k m₀ z y) (pull t T cx q m m₀ z out target i x y vis at_i elsewhere) c

end
end Frodo.Security.SeedOnly.UniformGate.Physical.HistoryGate
