import CoherentPayload
import BitDecode

/-! Recovery of the active instruction and data from its wire fields.
The two literal frames are read with the ordinary binary port parser.
The tag and index readers scan only their one-hot fields. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Payload
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact QuantumSparseStorage.SlotGates
open Control.Structural (Pass)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7600
set_option pp.maxSteps 400
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c H n : ℕ}


open MatrixOracle.Demand.Binary (sharedPart privatePart private_ok)

def readFrame (p : Profile) (r : Bits (frameWidth p)) : Frame p :=
  let a := (concat (a:=keyBits p + rowBits p)
    (b:=Figure5LimitedEncoding.bits p + Figure5QuantumCPA.width p)).symm r
  let b := (concat (a:=Figure5LimitedEncoding.bits p) (b:=Figure5QuantumCPA.width p)).symm a.2
  let z := (view p 0 (blank p 0)).1
  ((sharedPart p (List.ofFn a.1)).getD z.1,(privatePart p (List.ofFn b.1)).getD z.2.1,b.2)

theorem readFrame_ok (v : Frame p) : readFrame p (frameCode p v) = v := by
  change readFrame p (concat (MatrixOracle.Demand.Binary.shared p v.1,
    concat (privateAddr p v.2.1,v.2.2))) = v
  simp only [readFrame,Equiv.symm_apply_apply,private_ok,Option.getD_some]
  rw [MatrixOracle.Demand.Binary.shared_ok v.1]
  rfl

def readParts (H : ℕ) (b : Pin p w u H → Bool) : Parts p w u where
  op := readHot fun i => b (.inl i)
  target j := b (.inr (.inr (.inl (0,j))))
  left j := b (.inr (.inr (.inl (1,j))))
  right j := b (.inr (.inr (.inl (2,j))))
  first j := b (.inr (.inr (.inr (.inl (0,j)))))
  second j := b (.inr (.inr (.inr (.inl (1,j)))))
  user j := b (.inr (.inr (.inr (.inr (.inl j)))))
  latch j := b (.inr (.inr (.inr (.inr (.inr (.inl j))))))
  selection j := b (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))
  reply j := b (.inr (.inr (.inr (.inr (.inr (.inr (.inr j)))))))

theorem read_hot [NeZero n] (i : Fin n) : readHot (hot i) = i := Adaptive.read_ok i

theorem parts_ok (H : ℕ) (x : Output p w u) : readParts H (encode H x) = parts x := by
  unfold readParts
  rw [show (fun i => encode H x (.inl i)) = hot (parts x).op by rfl,read_hot]
  rfl

def readTime (H : ℕ) (b : Pin p w u H → Bool) : ℕ := (readHot fun j => b (.inr (.inl j))).val

theorem time_ok (v : Code p w u) {d : ℕ} (h : d ≤ H) :
    readTime H (encode H (some (v,d))) = d := by
  have he : (fun j => encode H (some (v,d)) (.inr (.inl j))) =
      hot (⟨d,Nat.lt_succ_of_le h⟩ : Fin (H+1)) := by
    funext j
    simp [encode,timeBit,hot,Fin.ext_iff]
  rw [readTime,he,read_hot]

variable [NeZero u]

def readCode (r : Parts p w u) : Option (Code p w u) :=
  match r.op.val with
  | 1 => some (.gate (.x (readHot r.target)))
  | 2 => some (.gate (.cx (readHot r.left) (readHot r.target)))
  | 3 => some (.gate (.ccx (readHot r.left) (readHot r.right) (readHot r.target)))
  | 4 => some (.gate (.had (readHot r.target)))
  | 5 => some (.gate (.t (readHot r.target)))
  | 6 => some (.gate (.tdg (readHot r.target)))
  | 7 => some (.gate (.read (readFrame p r.first) (readHot r.target)))
  | 8 => some (.gate (.swap (readFrame p r.first) (readFrame p r.second) (readHot r.target)))
  | 9 => some .expand
  | 10 => some .launch
  | 11 => some .digest
  | 12 => some .lanePre
  | 13 => some .lanePost
  | 14 => some (.observe (readHot r.target))
  | 15 => some (.select (readHot r.user) (ciphertext r.latch))
  | 16 => some .requestPre
  | 17 => some (.response (readHot r.user) (ciphertext r.latch) (Packed.unselect r.selection))
  | 18 => some .saveReply
  | 19 => some (.restore (Arithmetic.unpackBytes _ r.reply))
  | _ => none

theorem local_ok (l : Local (Frame p) (w+1)) : readCode (u:=u) (localPart l) = some (.gate l) := by
  cases l <;> simp [localPart,readCode,read_hot]
  · exact readFrame_ok _
  · exact ⟨readFrame_ok _,readFrame_ok _⟩

theorem code_ok (v : Code p w u) : readCode (describe v) = some v := by
  cases v with
  | gate l => exact local_ok l
  | _ => simp [describe,readCode,read_hot,ciphertext_roundtrip,Packed.unselect_ok,Arithmetic.unpack_bytes]

def decode (H : ℕ) (b : Pin p w u H → Bool) : Output p w u :=
  (readCode (readParts H b)).map fun v => (v,readTime H b)

theorem roundtrip {x : Output p w u} (hx : Valid H x) : decode H (encode H x) = x := by
  rw [decode,parts_ok]
  rcases x with _|⟨v,d⟩
  · rfl
  · rw [parts,code_ok,time_ok v (hx v d rfl)]
    rfl

theorem injective {x y : Output p w u} (hx : Valid H x) (hy : Valid H y)
    (e : encode H x = encode H y) : x = y :=
  (roundtrip hx).symm.trans ((congrArg (decode H) e).trans (roundtrip hy))

theorem tick (V : View p u c) (w : ℕ) (ops : List (Opcode p))
    (A : Pass) (i : ℕ) (xs : List (Tag p)) (hi : i ≤ H) :
    decode H (encode H (run V w ops A i xs)) = run V w ops A i xs :=
  roundtrip (run_valid_at V w ops A i xs hi)

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Pulse.Payload
