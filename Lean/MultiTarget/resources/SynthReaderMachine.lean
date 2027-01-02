import SynthReaderRows
import ReaderObsArithmetic
import StreamBit
import ReaderObsRotate
import StreamOfFn

/-!
The finite-control reader takes a serialized image and two live registers
(row and capacity). It emits precisely the selected word, preserves both
registers and restores the input tape. The address computation and both
bit scans run inside the streaming machine.
-/
namespace Frodo.Security.SeedOnly.UniformGate.SynthReader
open Simulation UniformCircuit UniformCircuit.Routine UniformCircuit.Routine.Streaming
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 650000

abbrev raw := fun (_ : ℕ) (tape : List Bool) => tape

def sliceAt {d : ℕ} {a b : ∀ _ : ℕ, List Bool → List ℕ → ℕ}
    (width : Counter raw d a) (idx : Counter raw d b) :
    Script raw d (fun n x r => fetch x (a n x r) (b n x r)) :=
  let offset := (idx.mul (width.add width)).weaken.weaken
  let flag := Read.bit (offset.add (Counter.reg ⟨1,by omega⟩))
  let data := Read.bit ((offset.add width.weaken.weaken).add (Counter.reg ⟨1,by omega⟩))
  let emit := (flag.pair data).branch
    (body := fun v _ _ _ => if v.1 = some true then v.2.toList else [])
    (fun v => Script.fixed (if v.1 = some true then v.2.toList else []))
  Script.each width (g := fun n tape r => cell tape (a n tape r) (b n tape r))
    emit (by intros; rfl)

def engine : Script raw 2 (fun _ tape r => fetch tape (atReg 1 r) (atReg 0 r)) :=
  sliceAt (Counter.reg (d := 2) 1) (Counter.reg 0)

def registers (m g : ℕ) := 2 * (m + g) + 2

def ticks (n m g : ℕ) := engine.time n (registers m g)

theorem ticks_poly {m g : ℕ → ℕ} (hm : Poly m) (hg : Poly g) :
    Poly fun n => ticks n (m n) (g n) :=
  engine.poly (((Poly.const 2).mul (hm.add hg)).add (Poly.const 2))

theorem emit {m g : ℕ} {f : Fin m → List Bool} (h : ∀ i, (f i).length ≤ g)
    (n : ℕ) (i : Fin m) :
    engine.program.OK (Routine.home n (image g f)) (Box.home [] (store [i.val,g] [])) ()
      (Routine.home n (image g f)) (Box.home [] (store [i.val,g] [])) (f i) (ticks n m g) := by
  have le : (store [i.val,g] []).length ≤ registers m g := by
    simp only [store_cons,store_nil,List.length_append,List.length_nil,Box.plen,Box.marks_len,registers]
    omega
  rw [← fetch_image h i]
  exact engine.correct n (image g f) [i.val,g] [] _ rfl le

end
end Frodo.Security.SeedOnly.UniformGate.SynthReader
