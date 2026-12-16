import FO.Update
import FO.Machine

/-!
# Executing each pulse with the reversible word programs

The two update passes share a history register. Both operate coherently,
including on inputs outside the image of a valid sorted database. The
gate count includes one baseline block per pulse and charges the actual
length of the selected implementation for each extra operation.
-/
noncomputable section
namespace FO.Poly
open Rev Update
variable {M C R W : Type} {ℓ n q : ℕ}

section
variable [LinearOrder M]

def physicalScratch (q : ℕ) (x : M) :
    Gates (Register M R (History (Buffer M R q) q) q) :=
  controlledList (2*(q+1)*(2*q+1)+(q+1))
    (fun b => (swapPlan q x b.2).expanded b.1)
    (fun b => by rw [Plan.expanded_eq,swapPlan_eq,swapScan_length])

lemma physicalScratch_eq (q : ℕ) (x : M) :
    physicalScratch (R:=R) q x = scratchScan q x := by
  have h : (fun b : Box M R q => (swapPlan q x b.2).expanded b.1) = swapScan x := by
    funext b
    rw [Plan.expanded_eq,swapPlan_eq]
  unfold physicalScratch scratchScan
  congr 1

def physicalExchange (x : M) (b : Bank M R q) : Bank M R q :=
  let z := run (physicalScratch q x ++ boxSwap q ++ physicalScratch q x)
    (b.1, blankHistory M R q,b.2)
  (z.1,z.2.2)

lemma physicalExchange_eq (x : M) (b : Bank M R q) :
    physicalExchange x b = runExchange x b := by
  simp only [physicalExchange, physicalScratch_eq, runExchange, exchangeScan]

end

variable [Fintype W]

section
variable [Fintype M] [LinearOrder M] [DecidableEq C]

def hardware (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n) :
    Pulse M C W ℓ n → Vec (Label M W ℓ n q) → Vec (Label M W ℓ n q)
  | .exchange a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      u ((m,s,b),k,r,if b then d else physicalExchange (a.addr w) d,w)
  | .read a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      let y := (Rev.run ((readPlan (a.addr w)).expanded d.1.1) (fun _ => none,s)).2
      u ((m,y,b),k,r,d,w)
  | .route a => fun u ⟨⟨m,s,b⟩,k,r,d,w⟩ =>
      let x := (Rev.run ((routePlan E c0 (a.addr w)).expanded d.1.1) (fun _ => none,m)).2
      u ((x,s,b),k,r,d,w)
  | p => pulse q m0 E c0 g H p

theorem hardware_eq (q : ℕ) (m0 : M) (E : M → Bits ℓ → C) (c0 : C)
    (g : M → Bits ℓ) (H : M → Bits n) :
    hardware (W:=W) q m0 E c0 g H = pulse q m0 E c0 g H := by
  funext p
  cases p <;> simp only [hardware,pulse,physicalExchange_eq,
    Plan.expanded_eq, readPlan_eq, routePlan_eq]

end

def gates (q : ℕ) : Pulse M C W ℓ n → ℕ
  | .exchange _ => 1 + 2 * (2 * ((q+q*9+1) + q*(q*15+q*63+9)) + (q+1)) + (q+1)
  | .read _ => 1 + (2*(1+q*9)+1)
  | .route _ => 1 + (2*(1+q*9)+5)
  | .cell => 1 + (Hadamard.elementary ℓ).length
  | _ => 1

/-- Neither the controls nor the two possibly different boxes influence
the instruction count of an exchange. -/
theorem gates_exchange [LinearOrder M] (q : ℕ) (a : Probe M (Bits ℓ) W) (x : M)
    (b d : Box M (Bits ℓ) q) :
    gates (n:=n) (C:=C) q (.exchange a) =
      1 + (swapPlan q x b.2).gates b.1 +
        (boxSwap (M:=M) (R:=Bits ℓ) (V:=History (Buffer M (Bits ℓ) q) q) q).length +
        (swapPlan q x d.2).gates d.1 := by
  rw [gates,swapPlan_gates,swapPlan_gates,boxSwap_length]
  omega

theorem gates_read [DecidableEq M] (q : ℕ) (a : Probe M (Bits ℓ) W) (x : M)
    (t : Tape M (Bits ℓ) q) :
    gates (n:=n) (C:=C) q (.read a) = 1 + (readPlan x).gates t := by
  rw [gates,readPlan_gates]

theorem gates_route [DecidableEq C] (q : ℕ) (a : Probe C (Option (Bits n)) W)
    (E : M → Bits ℓ → C) (c0 c : C) (t : Tape M (Bits ℓ) q) :
    gates (M:=M) (ℓ:=ℓ) q (.route a) = 1 + (routePlan E c0 c).gates t := by
  rw [gates,routePlan_gates]

theorem gates_cell (q : ℕ) :
    gates (M:=M) (C:=C) (W:=W) (ℓ:=ℓ) (n:=n) q .cell = 1 + (Hadamard.elementary ℓ).length :=
  rfl

end FO.Poly
