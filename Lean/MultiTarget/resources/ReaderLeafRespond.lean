import ReaderLeafFixed
import ReaderLeafDecode
import ReaderAlternative
import ReaderPublic

/-! Every fixed-board selector is computed from the actual branch
number and packet. A response reads the requested user's public key
or fallback, according to the presence of a candidate message. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly MatrixOracle
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9500
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8000
set_option pp.maxSteps 450
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Source.Adaptive.Readout
open UniformCircuit.Routine UniformCircuit.Routine.Streaming
variable {p : Profile} {u c w q k d : ℕ}
    {U C W : ℕ → ℕ} {j : ∀ n, Packet p (U n) (C n) → List ℕ → ℕ}

abbrev Shape (p : Profile) (w u : ℕ) :=
  Raw (Local (Source.Frame p) (w+1)) (Source.Cipher p) (Derive p) (Field p) (w+1) u

def operands (a : Option (Pulse.Code p w u)) : Option (Shape p w u) :=
  a.map (Pulse.Code.proxyTypeEquiv p w u).symm

def chosenOps (p : Profile) (W U : ℕ → ℕ)
    (v : ∀ n, Packet p (U n) (C n) → List ℕ → Option (Pulse.Code p (W n) (U n))) :=
  fun n x r => operands (v n x r)

def readOperands (a : Source.Family p U W) (sz : Sizes U C)
    {v : ∀ n, Packet p (U n) (C n) → List ℕ → Option (Pulse.Code p (W n) (U n))}
    (digit : Radix.Digit (packetInput p U C true) d (book p W U) v) :
    Decoded (packetInput p U C true) d (fun n => Radix.localGate p (W n+1)) (chosenOps p W U v) := by
  let ct : Radix (Source.Cipher p) := ⟨_,(Fintype.equivFin _).symm⟩
  let der : Radix (Derive p) := ⟨_,(Fintype.equivFin _).symm⟩
  let r : Radix (Field p) := ⟨_,(Fintype.equivFin _).symm⟩
  let gates := Pulse.localOrdinals p (UnaryPlan.ofUniform a.widthGen)
  refine parse _ ct der r ⟨digit.counter.congr ?_⟩
    ((Counter.unary gates.uniform 1).congr ?_)
    (((Counter.unary a.widthGen 1).add (Counter.const 1)).congr ?_)
    ((Counter.unary sz.users 1).congr ?_)
  · intro n x r _
    unfold chosenOps operands
    cases v n x r <;> rfl
  · intro n _ _ _
    rw [one_mul,Radix.size_eq]
  · intro n _ _ _
    rw [one_mul]
  · intro n _ _ _
    rw [one_mul]

variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

open Pulse.Fixed (BoardKey)

/-- The decoder decides which packet field to read before doing any lookup. -/
inductive Need (p : Profile)
  | ready (key : Option (BoardKey p))
  | fallback (ct : Source.Cipher p)
  | publicKey (ct : Source.Cipher p) (m : Field p)

def need (f : Flags (Source.Cipher p) (Derive p) (Field p)) : Need p :=
  let (on,e,l,g,a,b,y,r) := f
  if on then
    if e then .ready (some .expand)
    else if l then .ready (some .launch)
    else if g then .ready (some .digest)
    else if a then .ready (some .lanePre)
    else if b then .ready (some .lanePost)
    else match y,r with
      | some ⟨ct,none⟩,_ => .fallback ct
      | some ⟨ct,some arg⟩,_ => .publicKey ct arg.2.1
      | _,some z => .ready (some (.restore z))
      | _,_ => .ready (some .requestPre)
  else .ready none

def Need.fill (request : Need p) (pk : Pub p) (fb : Field p) : Option (BoardKey p) :=
  match request with
  | .ready k => k
  | .fallback ct => some (.fallback ct fb)
  | .publicKey ct m => some (.derived ct pk m)

def boardKey [NeZero u] (z : Packet p u c) (v : Pulse.Output p w u) : Option (BoardKey p) :=
  let args := operands (v.map Prod.fst)
  let i := index0 u (user args)
  (need (flags args)).fill (z.1.keys i) (z.1.fallback i)

theorem selectedTable [NeZero u] (z : Packet p u c) (v : Pulse.Output p w u) :
    boardKey z v = chosen z v := by
  rcases v with _|⟨a,t⟩
  · rfl
  · cases a with
    | response i ct y =>
      unfold boardKey
      change Need.fill _ (z.1.keys (index0 u i.val)) (z.1.fallback (index0 u i.val)) = _
      rw [index0_val]
      cases y <;> rfl
    | _ => rfl

variable [∀ n, NeZero (U n)]

def boardKeyAt (sz : Sizes U C)
    {v : ∀ n, Packet p (U n) (C n) → List ℕ → Pulse.Output p (W n) (U n)}
    (view : Decoded (packetInput p U C true) d (fun n => Radix.localGate p (W n+1))
      (chosenOps p W U (fun n x r => (v n x r).map Prod.fst))) :
    Read (packetInput p U C true) d (fun n x r => boardKey x (v n x r)) := by
  refine view.table.branchRead (body:=fun f n x r =>
    let args := operands ((v n x r).map Prod.fst)
    let i := index0 (U n) (user args)
    (need f).fill (x.1.keys i) (x.1.fallback i)) ?_
  intro f
  cases need f with
  | ready k => exact Read.const k
  | fallback ct => exact (fallbackAt view.owner sz).map (fun fb => some (BoardKey.fallback ct fb))
  | publicKey ct m => exact (keyAt view.owner sz).map (fun pk => some (BoardKey.derived ct pk m))

end
end Frodo.Security.SeedOnly.UniformGate.Routed.Joint.Switch.Focus.Leaf
