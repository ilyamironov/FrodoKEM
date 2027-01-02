import SelectPorts
namespace Frodo.Security.SeedOnly.UniformGate.Free
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 480
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {I K R : Type} [Fintype I] [Fintype K] [Fintype R]
open QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Source.Adaptive.Readout
open FreeDetect (Port clear)
variable {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local notation "cap" => caps j
local instance : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local instance (priority := 2000) {p : Profile} : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U cap Q
local notation "N" => Packed.Tick.Sweep.wires p W U cap Q (2*Q)
local notation "cx" => BitRecord.Select.direct p
local notation "ok" => BitRecord.Select.aligned p
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "B" => Aux p U × Port p × P
local notation "Z" => Register p N × B
local notation "ticks" => (1+8*Q)*(4*Q)
local notation "ops" => Source.Adaptive.Readout.output a j (Wire.PublicData.keys (Prod.fst z))
local notation "fit" => Source.Adaptive.Readout.output_le a j (Wire.PublicData.keys (Prod.fst z))
local notation "S" => BitSparse.Packed.reserveSize p W Q k₀

namespace Compact.Machine.SelectScan
open Compact.Placement
open AddressWire.Install (Moves)
open AddressWire (Plan Fragment)
attribute [local irreducible] AddressWire.Bridge.exchange placeWidth
local notation "Y" => Coherent.Synth.Stack p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2


local notation "F" => Coherent.Pins.Code p W U Q → Bool
local notation "D" => Val (addressWidth p) → Bool
local notation "d" => placeWidth a sz j
local notation "reg" => AddressWire.Space p (d+1)
local notation "board" => Port p × Bank p U × P
local notation "anc" => (fun r : board => (initial p N,(Prod.fst (Prod.snd r),clear p,clear p),Prod.fst r,Prod.snd (Prod.snd r)))
local notation "E" => addressRegister a sz j z
local notation "e₀" => packed a sz j z
local notation "op₀" => lift e₀ (packed_inj a sz j z)
variable (h : Tape p) (T : Table p) (mode : AddressWire.Mode p (placeWidth a sz j))
variable (hp : Ports a sz j z h T mode)

/-- Each index is a public loop counter, independent of the payload. -/
def present (i : Fin U) (r : board) : board :=
  ((Equiv.swap (clear p).1 (.inl (z.1.keys i)) r.1.1,r.1.2),r.2)

theorem present_inv (i : Fin U) : Function.Involutive (present a j z i) := by
  intro r
  simp only [present,Equiv.swap_apply_self]

def collect (i : Fin U) (r : board) : board :=
  (r.1,Free.toggle i r.1.2 r.2)

theorem collect_inv (i : Fin U) : Function.Involutive (collect a j (caps:=caps) i) := by
  intro r
  exact Prod.ext rfl (Free.toggle_twice i r.1.2 r.2)

def fetch (i : Fin U) : Program p reg :=
  let start : Program p reg := .block (.fixed (op₀ (present a j z i) (present_inv a j z i)))
  let ask := mode (directFragment a sz j z).code
  let copy : Program p reg := .block
    (.fixed (op₀ (collect a j (caps:=caps) i) (collect_inv a j (caps:=caps) i)))
  .seq start (.seq ask (.seq copy (.seq ask start)))

include hp in
theorem fetch_at (i : Fin U) (b : Bank p U) (x : P) (ψ : State reg) :
    Assembly.gate h T (fetch a sz j z mode i) ψ (e₀ (clear p,b,x)) =
      ψ (e₀ (clear p,Free.toggle i (digest z h i) (b,x))) := by
  let addr : Figure5QuantumCPA.Addr p := .inl (z.1.keys i)
  let start := op₀ (present a j z i) (present_inv a j z i)
  let ask := Assembly.gate h T (mode (directFragment a sz j z).code)
  let copy := op₀ (collect a j (caps:=caps) i) (collect_inv a j (caps:=caps) i)
  have he (s : State reg) (r : board) : start s (e₀ r) = s (e₀ (present a j z i r)) :=
    lift_at _ _ _ _ s r
  have hc (s : State reg) (r : board) : copy s (e₀ r) = s (e₀ (collect a j (caps:=caps) i r)) :=
    lift_at _ _ _ _ s r
  have ha (v : Bits (p.secBytes*8)) (b : Bank p U) (s : State reg) :
      ask s (e₀ ((addr,v),b,x)) = s (e₀ ((addr,QROM.wordXor v (digest z h i)),b,x)) :=
    private_row a sz j z h T mode hp addr v b x s
  have hz : QROM.wordXor (clear p).2 (digest z h i) = digest z h i := by
    funext j
    exact Bool.false_xor _
  have ht : QROM.wordXor (digest z h i) (digest z h i) = (clear p).2 := by
    funext j
    exact Bool.xor_self _
  change start (ask (copy (ask (start ψ)))) (e₀ (clear p,b,x)) = _
  rw [he]
  simp only [present,Equiv.swap_apply_left]
  change ask _ (e₀ ((addr,(clear p).2),b,x)) = _
  rw [ha,hz,hc]
  let result := Free.toggle i (digest z h i) (b,x)
  change ask (start ψ) (e₀ ((addr,digest z h i),result.1,x)) = _
  rw [ha,ht,he]
  simp only [present,addr,Equiv.swap_apply_right]
  rfl

def fetchAll : List (Fin U) → Program p reg
  | [] => .block (.fixed (LinearIsometryEquiv.refl ℂ _))
  | i::is => .seq (fetch a sz j z mode i) (fetchAll is)

include hp in
theorem fetchAll_at (is : List (Fin U)) (nd : is.Nodup) (b : Bank p U) (x : P) (ψ : State reg) :
    Assembly.gate h T (fetchAll a sz j z mode is) ψ (e₀ (clear p,b,x)) =
      ψ (e₀ (clear p,patch z h is b,x)) := by
  induction is generalizing ψ with
  | nil =>
    rw [show patch z h [] b = b by funext j; simp [patch]]
    rfl
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    change Assembly.gate h T (fetchAll a sz j z mode is) (Assembly.gate h T (fetch a sz j z mode i) ψ) _ = _
    rw [ih hn _,fetch_at a sz j z h T mode hp]
    have swap : Free.toggle i (digest z h i) (patch z h is b,x) =
        (patch z h (i::is) b,x) := by
      refine Prod.ext ?_ rfl
      funext r
      by_cases k : r = i
      · subst r; simp [Free.toggle,patch,hi]
      · simp [Free.toggle,patch,k]
    rw [swap]

include hp in
theorem digests (x : P) :
    Moves (Assembly.gate h T (fetchAll a sz j z mode (List.finRange U)))
      (Detector.link a sz j z x) (e₀ (clear p,digest z h,x)) := by
  intro ψ
  rw [fetchAll_at a sz j z h T mode hp _ (List.nodup_finRange _)]
  have he : patch z h (List.finRange U) (digest z h) = blank p U := by
    funext i k; simp [patch,QROM.wordXor,blank]
  rw [he]
  rfl

end Compact.Machine.SelectScan
end
end Frodo.Security.SeedOnly.UniformGate.Free
