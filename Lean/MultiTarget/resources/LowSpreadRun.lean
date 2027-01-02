import LowSpreadCode

/-! All live columns are represented directly by the packed board plus the
current prefix bits. The backwards sweep restores each prefix in reverse order. -/
namespace Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.First
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation UniformCircuit PrivateCoins Assembly MatrixOracle RewindAmplify
open Frodo.KEM (Profile)
open QuantumChallengeCell Physical.HeaderGate
open NormalForm.BitCircuit QuantumSparseStorage QuantumSparseStorage.SlotGates Figure5MeasuredMulti Figure5MixtureSecurity Games Wire
open FreeDetect (Port clear)
open AddressWire.Install (Moves)
open Mark.Route
open Source.Adaptive.Readout hiding detect advance
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub

variable {p : Profile} {users widths caps : ℕ → ℕ}
    (a : Source.Family p users widths) (sz : Sizes users caps) (j : ℕ)
    [hu : ∀ i, NeZero (users i)] [hc : ∀ i, NeZero (caps i)] (z : Packet p (users j) (caps j))
local instance (priority := 2500) {p : Profile} {w u q : ℕ} :
    DecidableEq (Coherent.Pins.Code p w u q) := Classical.typeDecidableEq _
local notation "W" => widths j
local notation "Q" => a.uniform.time j
local notation "U" => users j
local notation "k₀" => SynthField.need p W
local notation "ℓ" => WideRead.Board.reserve p W U (caps j) Q
local notation "P" => Coherent.Synth.Hardware p W U Q k₀ ℓ
local notation "M" => 2*(Q+Q)+2
local notation "board" => Port p × Bank p U × P
local notation "D" => placeWidth a sz j
local notation "N" => Packed.Tick.Sweep.wires p W U (caps j) Q (2*Q)
local notation "E" => SelectScan.packed a sz j z
attribute [local irreducible] placeWidth
local instance (p : Profile) : LinearOrder (Derive p) := BitRecord.Select.wireOrder p
local notation "B" => addressWidth p
local notation "cx" => BitRecord.Select.direct p
local notation "rs" => Coherent.Synth.bankRows p W U Q k₀ ℓ
local notation "Ans" => Val (addressWidth p) → Bool
local notation "reg" => AddressWire.Space p (D+1)


open Mark.Route.Spread (dest_read outside selected selected_tag selected_bit
  prefix_moves detect advance erase transfer transfer_moves step)

/-- Change only the typed answer. -/
def answer (x : board) (d : Ans) : board :=
  (x.1,x.2.1,x.2.2.1,d,x.2.2.2.2)

local notation "withAns" => answer a j (caps:=caps)
local notation "R" => Bits (M+1)
local notation "line" => tmp a sz j

/-- In the proof a live register is determined by the original board,
    the running XOR answer, and a vector of partial prefixes. -/
def state (x : board) (d : Ans) (b : R) : reg :=
  let y := E (withAns x d)
  (y.1,y.2.1,Function.extend line b y.2.2)

local notation "F" => state a sz j z

theorem partial_read (x : board) (d : Ans) (b : R) (k : Fin (M+1)) :
    (F x d b).2.2 (line k) = b k :=
  (tmp_inj a sz j).extend_apply _ _ _

theorem far_read (x : board) (d : Ans) (b : R) (r : Fin (D+1))
    (far : ∀ k, r ≠ line k) : (F x d b).2.2 r = (E (withAns x d)).2.2 r :=
  Function.extend_apply' _ _ _ (not_exists.mpr fun k => (far k).symm)

theorem zero_state (x : board) (d : Ans) : F x d (fun _ => false) = E (withAns x d) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun r => ?_))
  by_cases e : ∃ k, r = line k
  · obtain ⟨k,rfl⟩ := e
    rw [partial_read,clean]
  exact far_read a sz j z _ _ _ r (not_exists.mp e)

theorem partial_only (x : board) (d : Ans) (b : R) (k : Fin (M+1)) (v : Bool)
    (r : Fin (D+1)) (far : r ≠ line k) :
    (F x d (Function.update b k v)).2.2 r = (F x d b).2.2 r := by
  by_cases e : ∃ l, r = line l
  · obtain ⟨l,rfl⟩ := e
    rw [partial_read,partial_read,Function.update_of_ne (fun h => far (congrArg line h))]
  rw [far_read _ _ _ _ _ _ _ _ (not_exists.mp e),far_read _ _ _ _ _ _ _ _ (not_exists.mp e)]

theorem answer_only (x : board) (d d' : Ans) (r : Fin (D+1))
    (far : ∀ k, r ≠ out a sz j k) :
    (E (withAns x d')).2.2 r = (E (withAns x d)).2.2 r := by
  exact outside a sz j z (withAns x d) (withAns x d') rfl rfl rfl rfl r far

theorem state_only (x : board) (d d' : Ans) (b : R) (r : Fin (D+1))
    (rt : r ≠ tag a sz j) (far : ∀ k, r ≠ target a sz j k) :
    (F x d' b).2.2 r = (F x d b).2.2 r := by
  by_cases e : ∃ k, r = line k
  · obtain ⟨k,rfl⟩ := e
    rw [partial_read,partial_read]
  rw [far_read _ _ _ _ _ _ _ _ (not_exists.mp e),far_read _ _ _ _ _ _ _ _ (not_exists.mp e)]
  apply answer_only
  intro k
  refine Fin.addCases (m:=1) (n:=B) ?_ (fun l => far l) k
  intro l
  rw [show l = 0 from Subsingleton.elim _ _]
  exact rt

open Physical.Suffix
local notation "view₀" => values a j (caps:=caps)
variable (i : Fin (2*(a.uniform.time j+a.uniform.time j)+2))

theorem en_read (x : board) (d : Ans) (b : R) : (F x d b).2.2 (enable a sz j) = false := by
  rw [far_read _ _ _ _ _ _ _ _ (fun k => (enable_lt a sz j k).ne)]
  exact Low.scratch_read a sz j z (answer a j (caps:=caps) x d) _

theorem hit_read (x : board) (d : Ans) (b : R) :
    (F x d b).2.2 (hit a sz j i) = x.2.2.1.2 i := by
  rw [far_read _ _ _ _ _ _ _ _ (fun k => (tmp_lt a sz j i k).ne')]
  exact flag_value a sz j z i (answer a j (caps:=caps) x d)

theorem tag_read (x : board) (d : Ans) (b : R) :
    (F x d b).2.2 (tag a sz j) = d (.inl ()) := by
  let i : Fin M := 0
  rw [far_read _ _ _ _ _ _ _ _ (fun k => ((tmp_lt a sz j i k).trans (hit_lt a sz j i)).ne')]
  simp only [tag,out,dest_read]
  exact low (fun _ : Fin 1 => d (.inl ())) (fun k => d (.inr k)) 0

theorem target_read (x : board) (d : Ans) (b : R) (k : Fin B) :
    (F x d b).2.2 (target a sz j k) = d (.inr k) := by
  let i : Fin M := 0
  rw [far_read _ _ _ _ _ _ _ _ (fun r =>
    (((tmp_lt a sz j i r).trans (hit_lt a sz j i)).trans (tag_lt a sz j k)).ne')]
  simp only [target,out,dest_read]
  exact high (fun _ : Fin 1 => d (.inl ())) (fun l => d (.inr l)) k

theorem occ_read (x : board) (d : Ans) (b : R) :
    (F x d b).2.2 (occ a sz j i) = view₀ i x (.slot (.inl ())) := by
  rw [far_read _ _ _ _ _ _ _ _ (fun r =>
    (((tmp_lt a sz j i r).trans (hit_lt a sz j i)).trans (out_lt a sz j i 0)).ne')]
  simp only [occ,wire_value]
  rfl

theorem key_read (x : board) (d : Ans) (b : R) (k : Fin B) :
    (F x d b).2.2 (key a sz j i k) = view₀ i x (.slot (.inr (.inl k))) := by
  rw [far_read _ _ _ _ _ _ _ _ (fun r =>
    ((((tmp_lt a sz j i r).trans (hit_lt a sz j i)).trans (out_lt a sz j i 0)).trans
      (occ_lt a sz j i k)).ne')]
  simp only [key,wire_value]
  rfl

open Arithmetic.QExtract (firstFlag)
local notation "prev₀" => tmp a sz j i.castSucc
local notation "next₀" => tmp a sz j i.succ
local notation "hit₀" => hit a sz j i
variable (h : Tape p) (T : Table p)
local notation "V" => fun ops => Assembly.gate h T (AddressWire.run ops)

/-- Separate the first-hit test and the propagation step so the
    answer can change between them, before the reverse pass. -/
theorem stage_moves (x : board) (d : Ans) (b : R) (clean₀ : b i.succ = false) :
    let f := firstFlag (b i.castSucc) (x.2.2.1.2 i)
    let y := F x d (Function.update b i.succ f)
    let w := F x d (Function.update b i.succ (f ^^ b i.castSucc))
    Moves (V (detect p prev₀ next₀ hit₀)) (F x d b) y ∧
    Moves (V (advance p prev₀ next₀)) y w ∧
    Moves (V (erase p prev₀ next₀ hit₀)) w (F x d b) := by
  intro f y w
  refine prefix_moves (tmp_next a sz j i) (tmp_lt a sz j i i.succ) h T
    (F x d b) y w ?_ rfl rfl rfl rfl
    (partial_only a sz j z x d b i.succ f)
    (partial_only a sz j z x d b i.succ (f ^^ b i.castSucc)) ?_ ?_
  · rw [partial_read,clean₀]
  · simp only [y,partial_read,Function.update_self,hit_read,f]
  · simp only [w,y,partial_read,Function.update_self]

def mix (x : board) (d : Ans) (f : Bool) : Ans :=
  fun k => d k ^^ (f && selected a j (caps:=caps) x i k)

local notation "tr" => Route.Spread.transfer p (enable a sz j) next₀ (tag a sz j)
    (occ a sz j i) (key a sz j i) (target a sz j)

theorem copy_moves (x : board) (d : Ans) (b : R) :
    Moves (V tr) (F x d b) (F x (mix a j (caps:=caps) i x d (b i.succ)) b) := by
  refine transfer_moves (good a sz j i) h T _ _ (en_read a sz j z x d b) rfl rfl
    (state_only a sz j z x d _ b) ?_ ?_
  · rw [tag_read,tag_read,partial_read,occ_read,mix,selected_tag]
  · intro k
    rw [target_read,target_read,partial_read,occ_read,key_read,mix,selected_bit,Bool.and_assoc]

theorem rise_moves (x : board) (d : Ans) (b : R) (clean₀ : b i.succ = false) :
    let f := firstFlag (b i.castSucc) (x.2.2.1.2 i)
    let d' := mix a j (caps:=caps) i x d f
    Moves (V (rise a sz j i)) (F x d b)
      (F x d' (Function.update b i.succ (f ^^ b i.castSucc))) := by
  intro f d'
  have init := (stage_moves a sz j z i h T x d b clean₀).1
  have write := copy_moves a sz j z i h T x d (Function.update b i.succ f)
  rw [Function.update_self] at write
  have finish := (stage_moves a sz j z i h T x d' b clean₀).2.1
  dsimp only [rise]
  rw [AddressWire.run_append,AddressWire.run_append]
  exact (init.next write).next finish


section
local notation "result₀" => Route.Spread.step a j (caps:=caps)

/-- A subinterval starts at the indicated prefix, uses only the subsequent
    clean prefix bits, and returns them all. The answer may already be nonzero. -/
theorem sweep (x : board) (m : ℕ) (idx : Fin m → Fin M) (start : Fin (M+1))
    (seq₀ : ∀ k, (idx k).val = start.val + k.val)
    (d : Ans) (b : R) (avail : ∀ k, b (idx k).succ = false) :
    let v := SynthScan.spread cx m (fun k => rs x.2.2.2.2 (idx k))
      (fun k => x.2.2.1.2 (idx k)) (b start) d
    Moves (V (rows a sz j ((List.finRange m).map idx))) (F x d b) (F x v.answer b) := by
  induction m generalizing start d b with
  | zero => exact fun _ => rfl
  | succ m ih =>
    let i := idx 0
    let tail := fun k : Fin m => idx k.succ
    have first : start = i.castSucc := Fin.ext (by simpa [i] using (seq₀ 0).symm)
    have seq' (k : Fin m) : (tail k).val = i.succ.val + k.val := by
      simp only [tail,i,seq₀,Fin.val_succ,Fin.val_zero]
      omega
    let f := firstFlag (b i.castSucc) (x.2.2.1.2 i)
    let d' := mix a j (caps:=caps) i x d f
    let b' := Function.update b i.succ (f ^^ b i.castSucc)
    have free (k : Fin m) : b' (tail k).succ = false := by
      have ne : (tail k).succ ≠ i.succ := by
        have l := seq' k
        intro he
        have e := congrArg Fin.val he
        simp only [Fin.val_succ] at l e
        omega
      unfold b'
      rw [Function.update_of_ne ne]
      exact avail k.succ
    have go := rise_moves a sz j z i h T x d b (avail 0)
    have mid := ih tail i.succ seq' d' b' free
    let last := (SynthScan.spread cx m (fun k => rs x.2.2.2.2 (tail k))
      (fun k => x.2.2.1.2 (tail k)) (b' i.succ) d').answer
    have back := (stage_moves a sz j z i h T x last b (avail 0)).2.2
    have all := (go.next mid).next back
    dsimp only
    rw [List.finRange_succ,List.map_cons,List.map_map,rows_cons,
      AddressWire.run_append,AddressWire.run_append,first,SynthScan.spread]
    have hb : b' i.succ = (f ^^ b i.castSucc) := Function.update_self _ _ _
    unfold last at all
    rw [hb] at all
    exact all

theorem logical (x : board) :
    Moves (V (code a sz j)) (E x) (E (result₀ x)) := by
  have run := sweep a sz j z h T x M id 0 (fun k => by simp) x.2.2.2.1
    (fun _ => false) (fun _ => rfl)
  dsimp only at run
  rw [List.map_id,zero_state,zero_state] at run
  dsimp only [Route.Spread.step]
  rw [show x.2.2 = (x.2.2.1,x.2.2.2.1,x.2.2.2.2) from rfl,
    SynthScan.write_spread]
  exact run


end

end
end Frodo.Security.SeedOnly.UniformGate.Free.Compact.Machine.Mark.Low.First
