import BitPort

/-! A controlled query to either live port, including arbitrary initial
answer words and all spectator wires. The code is independent of both
oracle realizations. Each response is divided into pairs and at most one triple.
The controls use only single-wire Toffolis. -/
namespace Frodo.Security.SeedOnly.UniformGate.StructPort
open Frodo Figure5Profile Figure5Expansion QuantumPuncture Rewind QROM
open Frodo.KEM (Profile)
open PrivateCoins Assembly MatrixOracle.Fetch GHSFrodo
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 7000
set_option warn.classDefReducibility false
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {w : ℕ} (h : Tape p) (T : Table p)

def sharedView (p : Profile) :
    Header p ≃ (Shared.Address p × PortH p) × Bits (rowBits p) where
  toFun r := ((r.1.1,r.2),r.1.2)
  invFun r := ((r.1.1,r.2),r.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def hashView (p : Profile) :
    Header p ≃ (Figure5QuantumCPA.Addr p × PortT p) × Bits (p.secBytes*8) where
  toFun r := ((r.2.1,r.1),r.2.2)
  invFun r := (r.1.2,r.1.1,r.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem shared_wide (p : Profile) : 2 ≤ rowBits p := by
  have pos : 0 < Fintype.card (AdaptiveNoise.slots p.n .enc) :=
    Fintype.card_pos_iff.mpr ⟨.inr (.inr (0,0))⟩
  unfold rowBits
  omega

theorem hash_wide (p : Profile) : 2 ≤ p.secBytes * 8 := by
  unfold Profile.secBytes Profile.b
  cases p.level <;> decide

def sharedRouter (p : Profile) : Router (sharedView p) where
  pin := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
  read _ _ _ := rfl
  flip _ _ _ := rfl

def hashRouter (p : Profile) : Router (hashView p) where
  pin := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩
  read _ _ _ := rfl
  flip _ _ _ := rfl

def askShared (p : Profile) (c : Fin w) :=
  (sharedRouter p).controlled c .shared

def askHash (p : Profile) (c : Fin w) :=
  (hashRouter p).controlled c .privateHash

theorem shared_reads :
    Reads (sharedView p) (.shared : Op p w) h T
      (fun a => publicCode p (Shared.read T a.1)) := by
  rintro ⟨x,r⟩ y u ψ
  have hq := Shared.query_apply (viewT p w) (publicCode p) T ψ x
    (wordXor y (publicCode p (Shared.read T x))) (r,u)
  rw [wordXor_cancel] at hq
  exact hq

theorem hash_reads :
    Reads (hashView p) (.privateHash : Op p w) h T
      (fun a => privateCode p (h a.1)) := by
  rintro ⟨x,r⟩ y u ψ
  let e := viewH p w
  let D := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have eq : D (xorGate e (privateCode p) h ψ) =
      Reprogram.controlled (fun _ _ z => privateCode p z) h (D ψ) := by
    simp only [D,xorGate, GHS25.Selector.Multiplex.relabel, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hy (z : Bits (p.secBytes*8)) :
      Assembly.gate h T (block [.privateHash]) ψ ((r,x,z),u) =
        ψ ((r,x,wordXor z (privateCode p (h x))),u) :=
    congrArg (fun v : State (Basis _ _ _) => v (x,z,r,u)) eq
  specialize hy (wordXor y (privateCode p (h x)))
  rw [wordXor_cancel] at hy
  exact hy

theorem shared_ok (c : Fin w) (x : Shared.Address p) (r : PortH p)
    (y : Bits (rowBits p)) (u : Bits w) :
    Pull h T (askShared p c) (((x,y),r),u)
      (((x,if u c then wordXor y (publicCode p (Shared.read T x)) else y),r),u) :=
  (sharedRouter p).checked c .shared (shared_wide p) (shared_reads h T) (x,r) y u

theorem hash_ok (c : Fin w) (x : Figure5QuantumCPA.Addr p) (r : PortT p)
    (y : Bits (p.secBytes*8)) (u : Bits w) :
    Pull h T (askHash p c) ((r,x,y),u)
      ((r,x,if u c then wordXor y (privateCode p (h x)) else y),u) :=
  (hashRouter p).checked c .privateHash (hash_wide p) (hash_reads h T) (x,r) y u

theorem shared_cost (p : Profile) (c : Fin w) (v x y : ℕ) :
    (block (askShared p c)).weighted v x y = (BitLinear.gates (rowBits p) + 1)*y + 2*x :=
  (sharedRouter p).charge c .shared (shared_wide p) v x y

theorem hash_cost (p : Profile) (c : Fin w) (v x y : ℕ) :
    (block (askHash p c)).weighted v x y = (BitLinear.gates (p.secBytes*8) + 1)*y + 2*v :=
  (hashRouter p).charge c .privateHash (hash_wide p) v x y

theorem shared_length (p : Profile) (c : Fin w) :
    (askShared p c).length = BitLinear.gates (rowBits p) + 2 :=
  (sharedRouter p).length c .shared (shared_wide p)

theorem hash_length (p : Profile) (c : Fin w) :
    (askHash p c).length = BitLinear.gates (p.secBytes*8) + 2 :=
  (hashRouter p).length c .privateHash (hash_wide p)

theorem shared_physical (p : Profile) (c : Fin w) (d : ℕ) :
    blockPhysical d (askShared p c) = BitLinear.gates (rowBits p) + 2*1 + 1 :=
  (sharedRouter p).physical c .shared (shared_wide p) d

theorem hash_physical (p : Profile) (c : Fin w) (d : ℕ) :
    blockPhysical d (askHash p c) =
      BitLinear.gates (p.secBytes*8) + 2*(Op.privateHash (p:=p) (w:=w)).physical d + 1 :=
  (hashRouter p).physical c .privateHash (hash_wide p) d

end
end Frodo.Security.SeedOnly.UniformGate.StructPort
