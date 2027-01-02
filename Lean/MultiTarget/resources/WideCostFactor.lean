import WideCostVarying

/-! No additive overhead in the full compatibility comparison. Each
old startup already executes a header swap, and the old reflection
already scans the all-zero reply field. -/
namespace Frodo.Security.SeedOnly.UniformGate.Wide
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8500
set_option pp.maxSteps 440
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w n q d a k : ℕ}

private def scan (x : Bits n) := ∑ i : Fin n, 2*(tripleSequence (x i)).length

private theorem reflection_scan (x : Bits n) : reflectionCost n x = scan x + 6 := by
  unfold scan
  induction n with
  | zero => rw [reflectionCost,Finset.univ_eq_empty,Finset.sum_empty]; rfl
  | succ n ih =>
    rw [reflectionCost,ih,Fin.sum_univ_succ,Nat.add_assoc]
    rfl

private theorem scan_append (x : Bits a) (y : Bits n) :
    scan (concat (x,y)) = scan x + scan y := by
  unfold scan
  rw [Fin.sum_univ_add]
  simp only [Physical.Suffix.low,Physical.Suffix.high]

private theorem scan_zero (n : ℕ) : scan (n:=n) (fun _ => false) = 6*n := by
  simp only [scan,tripleSequence,List.length_cons,List.length_nil,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_comm _ _

private theorem scan_ge (x : Bits n) : 2*n ≤ scan x := by
  have h (i : Fin n) : 2 ≤ 2*(tripleSequence (x i)).length := by
    cases x i <;> decide
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simpa only [scan,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Nat.mul_comm n 2] using s

private theorem reply_large (p : Profile) :
    keyBits p + Figure5LimitedEncoding.bits p ≤ rowBits p := by
  rw [BitContract.row_length]
  obtain ⟨level,variant,generator⟩ := p
  cases level <;> cases variant <;> cases generator <;> decide

private theorem scan_header (p : Profile) :
    4*portWidth p ≤ scan (portCode p (initial p 0).1) := by
  let pub := publicAddr p (initial p 0).1.1.1
  let priv := privateAddr p (initial p 0).1.2.1
  change _ ≤ scan (concat (concat (pub,fun _ : Fin (rowBits p) => false),
    concat (priv,fun _ : Fin (p.secBytes*8) => false)))
  rw [scan_append,scan_append,scan_append,scan_zero,scan_zero]
  have u := scan_ge pub
  have v := scan_ge priv
  have l := reply_large p
  unfold portWidth
  omega

private theorem initial_reflection (p : Profile) (n : ℕ) :
    reflectionCost _ (binary p n (initial p n)) = scan (portCode p (initial p 0).1) + 6*n + 6 := by
  rw [reflection_scan]
  change scan (concat (portCode p (initial p 0).1,fun _ : Fin n => false)) + 6 = _
  rw [scan_append,scan_zero]

theorem reflection_factor (p : Profile) (w : ℕ) :
    6 + reflectionCost _ (binary p (span p (w+1)+1) (initial p _)) ≤
    4 * (6 + reflectionCost _ (binary p (w+1) (initial p _))) := by
  rw [initial_reflection,initial_reflection]
  have h := scan_header p
  unfold span
  omega

private theorem fetch_ge (e : Fin a ≃ Fetch.Location p) (w q : ℕ) :
    portWidth p ≤ blockPhysical q (Fetch.boot e w) := by
  let r : Fetch.RowID p := .inl (initial p 0).1.1.1
  let c := Fin.natAdd a (0 : Fin (w+1))
  let g : Op p (a+(w+1)) := .localGate (.swap (initial p 0).1 (Fetch.request r) c)
  have mem : g ∈ Fetch.boot e w := by
    refine List.mem_flatMap.mpr ⟨r,by simp,?_⟩
    simp [Fetch.batch,Fetch.batchAt,Fetch.ask,g,c]
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem mem
  have h : g.physical q = 25*portWidth p + 4 := rfl
  rw [eq,blockPhysical,List.map_append,List.map_cons,List.sum_append,List.sum_cons,h]
  omega

private theorem resize_ge (e : Fin a ≃ Fetch.Location p) (n b q : ℕ) (h : n = a+b+1) :
    portWidth p ≤ blockPhysical q (Fetch.resize e n b h) := by
  subst n
  exact fetch_ge e b q

theorem launch_ge (p : Profile) (w q : ℕ) :
    portWidth p ≤ blockPhysical q (Routed.Joint.launch p w) :=
  resize_ge _ _ _ _ (by unfold Routed.Joint.widthLast; omega)

open private sweep_emit probe_prices from WideCostBlocks
open Routed (Pieces sweep listing)

private theorem boot_factor (b : Pieces p w) (d t q : ℕ)
    (h : portWidth p ≤ blockPhysical q b.start) :
    blockPhysical q (listing (pieces b) d t).boot ≤
      4 * blockPhysical q (listing b d t).boot := by
  simp only [listing,pieces,sweep_emit]
  have s := start_price b.start q
  have min : 2 ≤ portWidth p := by unfold portWidth; rw [BitContract.row_length]; omega
  have m := emit_price (sweep (b.step .boot) d) q
  simp only [blockPhysical,List.map_append,List.sum_append] at *
  omega

theorem pass_factor (b : Pieces p w) (d t q : ℕ)
    (h : portWidth p ≤ blockPhysical q b.start) :
    (listing (pieces b) d t).passGates q ≤ 4 * (listing b d t).passGates q := by
  have s := boot_factor b d t q h
  have g := probe_prices b d t q
  have r : blockPhysical q (listing (pieces b) d t).tail ≤
      4 * blockPhysical q (listing b d t).tail := emit_price _ _
  have l : (listing (pieces b) d t).probes.length = (listing b d t).probes.length := by
    simp only [listing,List.length_ofFn]
  unfold Assembler.Listing.passGates
  rw [l]
  omega

theorem tape_factor (b : Pieces p w) (d t q j : ℕ)
    (h : portWidth p ≤ blockPhysical q b.start) :
    physical (span p (w+1)) t q j (Routed.emit (pieces b) d t) ≤
      4 * physical w t q j (Routed.emit b d t) := by
  rw [Routed.emit,Routed.emit,Assembler.physical_emit,Assembler.physical_emit,
    Nat.mul_add 4,mul_left_comm 4 (2*j+1),mul_left_comm 4 j]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (pass_factor b d t q h))
    (Nat.mul_le_mul_left _ (reflection_factor p w))

open QuantumChallengeCell Control.Structural
open Figure5MeasuredMulti Figure5MixtureSecurity Games Wire UniformCircuit
open Routed.Joint.Switch
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance
variable {U W C : ℕ → ℕ} (a : Source.Family p U W) (sz : Sizes U C)
  [∀ i, NeZero (U i)] [∀ i, NeZero (C i)]

/-- Full compatibility execution. This charges the primitive gates,
including all reflected and repeated passes, at common capacity q.
The serialized printer and parser have separate costs. -/
theorem blocks_factor (i q j : ℕ) (z : Packet p (U i) (C i)) :
    physical (width a sz i) (probes a i) q j (Routed.words a (blocks a sz) i z) ≤
      4 * physical ((full p).wires a sz i) (probes a i) q j ((full p).tape a sz i z) :=
  tape_factor ((full p).blocks a sz i z) (Routed.depth a i) (probes a i) q j
    (launch_ge p (Routed.Joint.innerWidth p (W i) (a.uniform.time i) ((full p).room a sz i)) q)

end
end Frodo.Security.SeedOnly.UniformGate.Wide
