import DirectEventPlan

/-! The external part of the row key is one record of fixed-profile size.
Challenge addresses include the slot. A reply address uses the receiver
and the recorded token, even for unrelated digests and submitted salts. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8800
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u w c n : ℕ}

/-- One of two ports or no read. -/
abbrev Address (p : Profile) (u c : ℕ) :=
  Option (Slot u c ⊕ Fin u × Cipher p × Option (Derive p))
abbrev Data (p : Profile) := Option ((Cipher p × Field p) ⊕ Field p × Field p)

def load (V : View p u c) : Address p u c → Data p
  | none => none
  | some (.inl j) => some (.inl ((V.body j,V.salt j),V.ret j))
  | some (.inr (i,ct,x)) =>
    let y := (x.map (fun a => V.tables.pre (V.pk i,a.2.1,ct.2))).getD (V.tables.fallback i)
    some (.inr (V.pk i,y))

def counter (s : Head p u c) (i : Fin u) : Option (Fin c) :=
  if e : s.count i < c then some ⟨_,e⟩ else none

def number (s : Head p u c) : Command p w u → Option (Fin c)
  | .challenge i => counter s i
  | _ => none

def refused (s : Head p u c) : Command p w u → Bool
  | .submit i ct => s.blocked i ct
  | _ => false

def address (j : Option (Fin c)) (d : Bool) (t : Option (Tag p)) :
    Command p w u → Address p u c
  | .challenge i => j.map fun k => .inl (i,k)
  | .submit i ct => if d then none else match t with
    | some (.selection x) => some (.inr (i,ct,x))
    | _ => none
  | _ => none

def decode (j : Option (Fin c)) (d : Bool) (a : Data p) : Sample p c :=
  if d then .refusal else match j,a with
    | some k,some (.inl (ct,r)) => .issue k ct r
    | none,some (.inr (v,y)) => .output v y
    | _,_ => .no

theorem sample_exact (V : View p u c) (s : Head p u c) (g : Command p w u) :
    decode (number s g) (refused s g)
      (load V (address (number s g) (refused s g) (front s).1 g)) = fetch V s g := by
  cases g with
  | idle | gate | expand | transform | observe => rfl
  | challenge i =>
    by_cases room : s.count i < c <;>
      simp [number,counter,refused,load,decode,fetch,address,room]
  | submit i ct =>
    cases ok : s.blocked i ct
    · rcases t : (front s).1 with _ | (_|_|_)
      all_goals
        change s.log.head? = _ at t
        simp [fetch,number,refused,decode,address,ok,t,load]
    · simp [fetch,refused,decode,ok]

abbrev Key (p : Profile) (w u c : ℕ) :=
  Cursors p w u × Bool × PairTag p × Option (Fin c) × Bool × Data p

def key (V : View p u c) (op : Opcode p) (r : Cursors p w u) (s : Head p u c) : Key p w u c :=
  let g := dispatch r op
  let j := number s g
  let d := refused s g
  let t := front s
  (r,decide (s.index = some 0),t,j,d,load V (address j d t.1 g))

def action (op : Opcode p) (z : Key p w u c) : Move p w u c :=
  let (r,zero,t,j,d,a) := z
  choose zero t (decode j d a) (dispatch r op)

theorem key_exact (V : View p u c) (op : Opcode p) (r : Cursors p w u) (s : Head p u c)
    (k : Continue p w u c) :
    applyMove s k (action op (key V op r s)) = visit V s k (dispatch r op) := by
  simp only [action,key,sample_exact,moves]

theorem key_count (p : Profile) (w u c : ℕ) :
    Fintype.card (Key p w u c) =
      (w+1)^3 * u * localCard p *
        (2 * (Fintype.card (PairTag p) * ((c+1) * (2 * Fintype.card (Data p))))) := by
  unfold Key
  simp only [Fintype.card_prod,state_card,Fintype.card_bool,Fintype.card_option,Fintype.card_fin]

theorem key_poly (p : Profile) {w u c : ℕ → ℕ}
    (hw : Poly w) (hu : Poly u) (hc : Poly c) :
    Poly fun i => Fintype.card (Key p (w i) (u i) (c i)) := by
  simp only [key_count]
  have h := (((hw.add (Poly.const 1)).pow 3).mul hu).mul (Poly.const (localCard p))
  exact h.mul ((Poly.const 2).mul ((Poly.const _).mul ((hc.add (Poly.const 1)).mul
    (Poly.const _))))

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout
