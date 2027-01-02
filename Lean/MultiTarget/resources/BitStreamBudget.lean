import BitStreamCost

/-! Binary implementation of the bit-length contract. The six machines
each write one bit or nothing per transition. Costs include stored
outputs of all machines, scan charges, row access, and private gates. -/
namespace Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit BitBudget
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open Figure5LimitedEncoding (bits)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w v : ℕ → ℕ}

variable {users caps work wires : ℕ → ℕ}
open BitContract (size scale window Allowed ceiling)

variable (s : Sizes users caps) (a : Source.Family p users work)
  (b : Target p users caps wires)

def actual (n l : ℕ) : Bill where
  setupTime := setupTime s a n
  setupSpace := setupSpace s a n
  emitTime := b.printTime n
  emitSpace := b.printSpace n
  clock := b.clock n
  wires := wires n
  inputBits := b.inputLen n
  slots := users n*caps n
  drawBits := drawBits p (users n) (caps n)
  rows := b.rowCalls n
  rowCost := rowPrice p
  address := b.portBits
  field := bits p
  port := portWidth p
  probes := probes a n
  log := l
  window := 2^l

theorem exact_cost (n l : ℕ) :
    (actual s a b n l).time = setupTime s a n + b.time n (probes a n) l ∧
    (actual s a b n l).space = setupSpace s a n + b.space n (probes a n) l :=
  ⟨rfl,rfl⟩

theorem lengths (n l : ℕ) (h : Allowed (probes a n) l) :
    (actual s a b n l).Lengths (size (caps:=caps) a n) := by
  have hw := window _ _ h
  have hl : l ≤ 2^l := Nat.lt_two_pow_self.le
  unfold size scale
  constructor <;> dsimp only [actual, Target.inputLen, Target.rowCalls, Target.portBits]
    <;> first | omega | split <;> omega

/-- The generator and width checks do not depend on the iteration count. -/
def Paid (cs : List ℕ) (n : ℕ) :=
  (actual s a b n 0).Implementation (BitBudget.eval cs (size (caps:=caps) a n))

theorem paid_mode (cs : List ℕ) (n l : ℕ) (h : Paid s a b cs n) :
    (actual s a b n l).Implementation (BitBudget.eval cs (size (caps:=caps) a n)) :=
  ⟨h.setup,h.auxiliary,h.emit,h.memory,h.clock,h.width⟩

theorem prices (cs : List ℕ) (n l : ℕ) (paid : Paid s a b cs n)
    (h : Allowed (probes a n) l) :
    setupTime s a n + b.time n (probes a n) l ≤ (ceiling (caps:=caps) a cs n).time ∧
    setupSpace s a n + b.space n (probes a n) l ≤ (ceiling (caps:=caps) a cs n).space :=
  Bill.bound _ (paid_mode s a b cs n l paid) (lengths s a b n l h)

theorem execution (cs : List ℕ) (n l : ℕ) (paid : Paid s a b cs n)
    (h : Allowed (probes a n) l) (A : Oracle p) (z : PublicData p (users n) (caps n))
    (j : Fin (2^l)) (seed : Coins p (b.bound n l)) :
    setupTime s a n + b.runTime (probes a n) n l j A z ≤ (ceiling (caps:=caps) a cs n).time ∧
    setupSpace s a n + b.allocated n (probes a n) l ≤ (ceiling (caps:=caps) a cs n).space := by
  obtain ⟨t,m⟩ := b.limits n (probes a n) l A z j seed
  obtain ⟨pt,pm⟩ := prices s a b cs n l paid h
  exact ⟨(Nat.add_le_add_left t _).trans pt,(Nat.add_le_add_left m _).trans pm⟩

/-- A diagonal family can change profile, schedule and source size.
The same list of coefficients must work at every index. -/
structure Instance where
  profile : Profile
  u : ℕ → ℕ
  c : ℕ → ℕ
  w : ℕ → ℕ
  v : ℕ → ℕ
  sizes : Sizes u c
  source : Source.Family profile u w
  target : Target profile u c v
  n : ℕ
  log : ℕ
  valid : Allowed (probes source n) log

namespace Instance
def length (x : Instance) := size (caps:=x.c) x.source x.n
def bill (x : Instance) := actual x.sizes x.source x.target x.n x.log

theorem varying (cs : List ℕ) (jobs : ℕ → Instance)
    (small : Poly (fun i => (jobs i).length))
    (paid : ∀ i, let x := jobs i
                 Paid x.sizes x.source x.target cs x.n) :
    Poly (fun i => (jobs i).bill.time) ∧ Poly (fun i => (jobs i).bill.space) := by
  apply Bill.varying cs small (fun i => (jobs i).bill)
  · exact fun i => lengths _ _ _ _ _ (jobs i).valid
  · exact fun i => paid_mode _ _ _ cs _ _ (paid i)

end Instance

/-- The same polynomial bounds the number of states and steps for
each source-size, description, width and limit generator. -/
structure Machines (cs : List ℕ) (n : ℕ) : Prop where
  users : Fits s.users n (BitBudget.eval cs (size (caps:=caps) a n))
  capsGen : Fits s.caps n (BitBudget.eval cs (size (caps:=caps) a n))
  sourceClock : Fits a.boundGen n (BitBudget.eval cs (size (caps:=caps) a n))
  emit : Fits b.output n (BitBudget.eval cs (size (caps:=caps) a n))
  width : Fits b.widthGen n (BitBudget.eval cs (size (caps:=caps) a n))
  targetClock : Fits b.clockGen n (BitBudget.eval cs (size (caps:=caps) a n))

private theorem triple {x y z m : ℕ} (a : x ≤ m) (b : y ≤ m) (c : z ≤ m) :
    x+y+z ≤ 3*m := by omega

/-- A binary output and its end marker need two bits per written symbol.
The input, unary index and printer steps have separate charges. -/
theorem binary_ram {X : ℕ → Type} {input : ∀ n, X n → List Bool}
    {output : ∀ n, X n → List Bool} (m : Uniform input output) {n S g k : ℕ}
    (h : Fits m n g) (len : n+k ≤ S) : m.space n k ≤ 9*g+3*S+10 := by
  rcases h with ⟨hs,ht⟩
  unfold Uniform.space Machine.space symbolWidth
  rw [Fintype.card_bool,show Nat.clog 2 2 = 1 by decide]
  omega

def allowance (cs : List ℕ) := plus [24,56,32] (cs.map (27*·))

theorem allowance_eq (cs : List ℕ) (S : ℕ) :
    BitBudget.eval (allowance cs) S = (2*S+2)*(16*S+12) + 27*BitBudget.eval cs S := by
  simp only [allowance,plus_eval,BitBudget.eval,multiple]
  ring

theorem of_machines (cs : List ℕ) (n : ℕ) (h : Machines s a b cs n) :
    Paid s a b (allowance cs) n := by
  let S := size (caps:=caps) a n
  let g := BitBudget.eval cs S
  have hn : n+0 ≤ S := by unfold S size scale; omega
  have pos : 1 ≤ S := by unfold S size scale; omega
  have d := lengths s a b n 0 (Or.inl rfl)
  have tin : n+b.inputLen n ≤ S := by
    unfold S size scale Target.inputLen
    split <;> omega
  have step : probes a n ≤ S := d.probes
  have su := binary_ram s.users h.users hn
  have sc := binary_ram s.caps h.capsGen hn
  have sq := binary_ram a.boundGen h.sourceClock hn
  have se := binary_ram b.output h.emit tin
  have sw := binary_ram b.widthGen h.width hn
  have sb := binary_ram b.clockGen h.targetClock hn
  have tm : windowTicks (probes a n) ≤ (2*S+2)*(16*S+12) := by
    unfold windowTicks windowSpace; gcongr
  have sp : windowSpace (probes a n) ≤ 16*S+12 := by unfold windowSpace; omega
  have setup : setupTime s a n ≤ 3*g + (2*S+2)*(16*S+12) := by
    exact Nat.add_le_add (triple h.users.2 h.capsGen.2 h.sourceClock.2) tm
  have memory : setupSpace s a n ≤ 3*(9*g+3*S+10) + (16*S+12) :=
    Nat.add_le_add (triple su sc sq) sp
  have emit : b.printTime n ≤ 16*g := by
    have h₁ : b.output.time n ≤ g := h.emit.2
    have h₂ : b.widthGen.time n ≤ g := h.width.2
    have h₃ : b.clockGen.time n ≤ g := h.targetClock.2
    unfold Target.printTime
    omega
  have storage : b.printSpace n ≤ 3*(9*g+3*S+10) := triple se sw sb
  have wires_le : wires n ≤ g :=
    (show wires n ≤ b.widthGen.time n by simpa using b.widthGen.length n ()).trans h.width.2
  have clock_le : b.clock n ≤ g :=
    (show b.clock n ≤ b.clockGen.time n by simpa using b.clockGen.length n ()).trans h.targetClock.2
  unfold Paid
  rw [allowance_eq]
  change Bill.Implementation _ ((2*S+2)*(16*S+12) + 27*g)
  have floor := Nat.mul_le_mul_right (16*S+12) (show 4 ≤ 2*S+2 by omega)
  constructor
  · exact setup.trans (by omega)
  · exact memory.trans (by omega)
  · exact emit.trans (by omega)
  · exact storage.trans (by omega)
  · exact clock_le.trans (by omega)
  · exact wires_le.trans (by omega)

theorem necessary (cs : List ℕ) (n : ℕ) (h : Paid s a b cs n) :
    Machines s a b cs n := by
  have t := h.setup
  have m := h.auxiliary
  have e := h.emit
  have r := h.memory
  dsimp only [actual,setupTime,setupSpace,Target.printTime,Target.printSpace] at t m e r
  constructor
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=b.inputLen n) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega
  · apply fits_of_cost _ (a:=0) <;> omega


theorem varying (cs : List ℕ) (jobs : ℕ → Instance)
    (small : Poly (fun i => (jobs i).length))
    (costs : ∀ i, let x := jobs i
                  Machines x.sizes x.source x.target cs x.n) :
    Poly (fun i => (jobs i).bill.time) ∧ Poly (fun i => (jobs i).bill.space) :=
  Instance.varying (allowance cs) jobs small (fun i => of_machines _ _ _ _ _ (costs i))


end
end Frodo.Security.SeedOnly.UniformGate.MatrixOracle.Streamed
