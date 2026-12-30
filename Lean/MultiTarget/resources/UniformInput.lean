import UniformMachine
import SeededGame

/-! Serialize the actual Figure 5 input in increasing user and challenge
order. All field lengths are fixed by the profile. Neither an expansion
table nor a private function is passed to the description generator. -/
namespace Frodo.Security.SeedOnly.UniformGate
open Frodo Figure5Profile Figure5Wire Simulation
open Frodo.KEM (Profile)
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 320000

private structure Block (A : Type) where
  width : ℕ
  write : A → List Bool
  size : ∀ x, (write x).length = width
  inj : Function.Injective write

namespace Block
variable {A B : Type}

private def pair (a : Block A) (b : Block B) : Block (A × B) where
  width := a.width + b.width
  write x := a.write x.1 ++ b.write x.2
  size x := by simp only [List.length_append,a.size,b.size]
  inj := by
    intro x y h
    obtain ⟨l,r⟩ := List.append_inj h ((a.size x.1).trans (a.size y.1).symm)
    exact Prod.ext (a.inj l) (b.inj r)

private def bank (a : Block A) (n : ℕ) : Block (Fin n → A) where
  width := n*a.width
  write x := (List.ofFn (fun i => a.write (x i))).flatten
  size x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,List.flatten_cons,List.length_append,a.size,Nat.succ_mul,Nat.add_comm]
      exact congrArg (· + a.width) (ih fun i => x i.succ)
  inj := by
    induction n with
    | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
    | succ n ih =>
      intro x y h
      dsimp only at h
      rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons] at h
      obtain ⟨l,r⟩ := List.append_inj h ((a.size (x 0)).trans (a.size (y 0)).symm)
      have ht := ih (a₁ := fun i => x i.succ) (a₂ := fun i => y i.succ) r
      funext i
      refine Fin.cases (a.inj l) (fun j => congrFun ht j) i

end Block

private def key (p : Profile) : Block (Pub p) :=
  ⟨8*p.pkBytes, (fields p).pk, fun _ => field_length _, pk_field_inj p⟩

private def byteBlock (n : ℕ) : Block (Ietf.Bytes n) :=
  ⟨8*n, field, field_length, field_inj n⟩

private def ciphertext (p : Profile) : Block (Body p) :=
  ⟨8*(p.packedBytes 8 p.n + p.packedBytes 8 8), (fields p).body,
    fun _ => field_length _, body_field_inj p⟩

private abbrev Piece (p : Profile) := Salt p × Field p × Field p × Body p × Field p

private def piece (p : Profile) : Block (Piece p) :=
  let f := byteBlock p.secBytes
  (byteBlock p.saltBytes).pair (f.pair (f.pair ((ciphertext p).pair f)))

variable {p : Profile} {u c : ℕ}

private def contents (z : Wire.PublicData p u c) : Fin u → Fin c → Piece p :=
  fun i j => (z.salt (i,j),z.pads.1 (i,j),z.pads.2 (i,j),z.body (i,j),z.candidate (i,j))

def sourceInput (pk : Fin u → Pub p) := ((key p).bank u).write pk

def publicInput (z : Wire.PublicData p u c) :=
  sourceInput z.keys ++ (((byteBlock p.secBytes).bank u).write z.fallback ++
    (((piece p).bank c).bank u).write (contents z))

theorem sourceInput_injective : Function.Injective (sourceInput (p:=p) (u:=u)) :=
  ((key p).bank u).inj

theorem publicInput_injective : Function.Injective (publicInput (p:=p) (u:=u) (c:=c)) := by
  rintro ⟨k,f,s,⟨a,b⟩,r,m⟩ ⟨k',f',s',⟨a',b'⟩,r',m'⟩ h
  obtain ⟨hk,h⟩ := List.append_inj h
    ((((key p).bank u).size k).trans (((key p).bank u).size k').symm)
  obtain ⟨hf,h⟩ := List.append_inj h
    ((((byteBlock p.secBytes).bank u).size f).trans (((byteBlock p.secBytes).bank u).size f').symm)
  have ek : k = k' := ((key p).bank u).inj hk
  have ef : f = f' := ((byteBlock p.secBytes).bank u).inj hf
  have eq := (((piece p).bank c).bank u).inj h
  have ent (i : GHS5.Slot u c) :
      (s i,a i,b i,r i,m i) = (s' i,a' i,b' i,r' i,m' i) :=
    congrFun (congrFun eq i.1) i.2
  simp only [Prod.mk.injEq] at ent
  have es := funext fun i => (ent i).1
  have ea := funext fun i => (ent i).2.1
  have eb := funext fun i => (ent i).2.2.1
  have er := funext fun i => (ent i).2.2.2.1
  have em := funext fun i => (ent i).2.2.2.2
  rw [ek,ef,es,ea,eb,er,em]

def challengeSize (p : Profile) :=
  8*p.saltBytes + (8*p.secBytes + (8*p.secBytes +
    (8*(p.packedBytes 8 p.n + p.packedBytes 8 8) + 8*p.secBytes)))

def inputSize (p : Profile) (u c : ℕ) :=
  u*(8*p.pkBytes) + (u*(8*p.secBytes) + u*(c*challengeSize p))

theorem sourceInput_exact (pk : Fin u → Pub p) :
    (sourceInput pk).length = u*(8*p.pkBytes) :=
  ((key p).bank u).size _

theorem sourceInput_length (pk : Fin u → Pub p) :
    (sourceInput pk).length ≤ inputSize p u 0 := by
  rw [sourceInput_exact]
  exact Nat.le_add_right _ _

theorem publicInput_exact (z : Wire.PublicData p u c) :
    (publicInput z).length = inputSize p u c := by
  rw [publicInput,List.length_append,List.length_append,sourceInput_exact,Block.size,Block.size]
  rfl

theorem publicInput_length (z : Wire.PublicData p u c) :
    (publicInput z).length ≤ inputSize p u c :=
  (publicInput_exact z).le

theorem inputSize_poly (p : Profile) {u c : ℕ → ℕ} (hu : Poly u) (hc : Poly c) :
    Poly (fun n => inputSize p (u n) (c n)) :=
  (hu.mul (Poly.const _)).add ((hu.mul (Poly.const _)).add
    (hu.mul (hc.mul (Poly.const _))))

end
end Frodo.Security.SeedOnly.UniformGate
