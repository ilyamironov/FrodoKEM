import AddressBridgeSwap
namespace Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Frodo.KEM (Profile)
open PrivateCoins Assembly Figure5LimitedEncoding QuantumLimitedBitCost
open StructPort Physical.HeaderGate
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 8500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {n w m q : ℕ} {A I R D : Type}

variable {e : Header p ≃ D × Bits n} (f : Router e) (dst : Fin n ↪ Fin w)
    (v : Bits n → Bits w) (hv : Fits v dst)
    (d : D) (h : Tape p) (T : Table p) (ψ : State (Space p w)) (z : Bus p)

def sweep (js : List (Fin n)) := js.flatMap (swap f dst)
def exchange := sweep f dst (List.finRange _)
def mix (x y : Bits n) (js : List (Fin n)) : Bits n :=
  fun i => if i ∈ js then y i else x i

theorem mix_cons (x y : Bits n) (js : List (Fin n)) (j : Fin n) (hj : j ∉ js) :
    Function.update (mix x y js) j (mix y x js j) = mix x y (j::js) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [mix,hj]
  · simp [mix,hi]

include hv in
theorem sweep_at (x y : Bits n) (js : List (Fin n)) (nd : js.Nodup) :
    gate h T (run (sweep f dst js)) ψ (z,e.symm (d,x),v y) =
      ψ (z,e.symm (d,mix x y js),v (mix y x js)) := by
  induction js generalizing ψ with
  | nil =>
    have nil (u b : Bits n) : mix u b [] = u := by funext i; simp [mix]
    rw [nil,nil]
    rfl
  | cons j js ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp nd
    change gate h T (run (swap f dst j ++ sweep f dst js)) ψ _ = _
    rw [run_append,LinearIsometryEquiv.trans_apply,ih _ hn,
      swap_at f dst v hv d h T ψ z,mix_cons _ _ _ _ hj,mix_cons _ _ _ _ hj]

include hv in
theorem exchange_at (x y : Bits n) :
    gate h T (run (exchange f dst)) ψ (z,e.symm (d,x),v y) = ψ (z,e.symm (d,y),v x) := by
  have all (u b : Bits n) : mix u b (List.finRange _) = b := by funext i; simp [mix]
  rw [exchange,sweep_at f dst v hv d h T ψ z _ _ _ (List.nodup_finRange _),all,all]

/-- The address uses fixed projections of the encoded state.
Changing the reply leaves every other work bit unchanged. -/
structure Route (work : I → Bits w) (view : I ≃ QROM.Basis A R n)
    (encode : A → Bits m) (src : Fin m → Fin w) (dst : Fin n ↪ Fin w) : Prop where
  address : ∀ a b r, (work (view.symm (a,b,r))) ∘ src = encode a
  target : ∀ a b r j, work (view.symm (a,b,r)) (dst j) = b j
  frame : ∀ a b b' r i, (∀ j, i ≠ dst j) →
    work (view.symm (a,b,r)) i = work (view.symm (a,b',r)) i

theorem Route.fits {work : I → Bits w} {view : I ≃ QROM.Basis A R n}
    {encode : A → Bits m} {src : Fin m → Fin w} {dst : Fin n ↪ Fin w}
    (route : Route work view encode src dst) (a : A) (r : R) :
    Fits (fun b => work (view.symm (a,b,r))) dst :=
  ⟨fun b => route.target a b r,fun b b' => route.frame a b b' r⟩

def embed (work : I → Bits w) (i : I) : Space p w :=
  (empty p,(initial p 0).1,work i)

def lookupT (src : Fin (keyBits p) → Fin w) (dst : Fin (rowBits p) ↪ Fin w) :=
  exchange (sharedRouter p) dst ++ invokeT src ++ exchange (sharedRouter p) dst

def lookupH (src : Fin (bits p) → Fin w) (dst : Fin (p.secBytes*8) ↪ Fin w) :=
  exchange (hashRouter p) dst ++ invokeH src ++ exchange (hashRouter p) dst

end
end Frodo.Security.SeedOnly.UniformGate.AddressWire.Bridge
