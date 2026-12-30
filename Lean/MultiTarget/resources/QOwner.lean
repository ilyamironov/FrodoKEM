import UniformExtract

/-! Select the first registered user with the requested digest. A fixed
Toffoli bank fetches a digest from the live one-hot query. Its destination
is disjoint from every entry, including the queried user's own entry.
The order is the order used by Wire.digestOwner, even on collisions. -/
namespace Frodo.Security.SeedOnly.UniformGate.Owner
open Frodo Figure5Profile
open Frodo.KEM (Profile)
open RowCheck (compareLive compareLive_eq)
noncomputable section
set_option maxHeartbeats 780000
set_option maxRecDepth 7500
variable {u w : ℕ}

def hot (j : Fin u) := fun i => decide (i = j)

/-- One Toffoli per destination bit per user. -/
def mux (f : Fin u → Bits w) (select : Bits u) : List (Fin u) → Bits w → Bits w
  | [], out => out
  | i::is, out =>
    let y := mux f select is out
    fun k => y k ^^ (select i && f i k)

private theorem mux_list (f : Fin u → Bits w) (j : Fin u) (xs : List (Fin u)) (nd : xs.Nodup)
    (out : Bits w) :
    mux f (hot j) xs out = if j ∈ xs then QROM.wordXor out (f j) else out := by
  induction xs with
  | nil => simp [mux]
  | cons i is ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [mux,ih tail]
    by_cases same : i = j
    · subst i; simp [hot,ne]; rfl
    · simp [hot,same,Ne.symm same,List.mem_cons]

theorem mux_eq (f : Fin u → Bits w) (j : Fin u) (out : Bits w) :
    mux f (hot j) (List.finRange u) out = QROM.wordXor out (f j) := by
  rw [mux_list f j _ (List.nodup_finRange u),ite_eq_left (by simp)]

/-- XOR the OR of the incoming prefix and match into a fresh wire. -/
def advance (old hit dst : Bool) := dst ^^ old ^^ hit ^^ (old && hit)

def retreat (old hit dst : Bool) := dst ^^ (old && hit) ^^ hit ^^ old

theorem advance_clean (old hit : Bool) :
    advance old hit false = (old || hit) ∧
    retreat old hit (advance old hit false) = false := by
  cases old <;> cases hit <;> decide

/-- A CNOT and one Toffoli write the first-match flag. -/
def pulse (old hit : Bool) (i : Fin u) (out : Bits u) :=
  Function.update out i (out i ^^ hit ^^ (old && hit))

theorem pulse_eq (old hit : Bool) (i : Fin u) (out : Bits u) :
    pulse old hit i out =
      if !old && hit then QROM.wordXor out (hot i) else out := by
  funext j
  by_cases e : j = i
  · subst j
    cases old <;> cases hit <;> simp [pulse,hot,QROM.wordXor]
  · cases old <;> cases hit <;> simp [pulse,hot,QROM.wordXor,e]

variable [NeZero u]

def stepGates (w : ℕ) := 2*(8*w+1)+8

/-- Return the output bits, the pair of cleared flags at each position
and the total gate count. At the end toggle user zero if the digest
was absent. This final write costs one X and one CNOT. -/
def scan (f : Fin u → Bits w) (d : Bits w) :
    List (Fin u) → Bool → Bits u → Bits u × List (Bool × Bool) × ℕ
  | [], old, out => (Function.update out 0 ((!out 0) ^^ old),[],2)
  | i::is, old, out =>
    let a := compareLive (f i) d true false
    let next := advance old a.1 false
    let r := scan f d is next (pulse old a.1 i out)
    let prev := retreat old a.1 next
    let b := compareLive a.2.2.1 d true a.1
    (r.1,(b.1,prev)::r.2.1,a.2.2.2+3+2+r.2.2+3+b.2.2.2)

def choose (f : Fin u → Bits w) (d : Bits w) (xs : List (Fin u)) : Fin u :=
  xs.foldr (fun i old => if f i = d then i else old) 0

theorem scan_eq (f : Fin u → Bits w) (d : Bits w) (xs : List (Fin u))
    (old : Bool) (out : Bits u) :
    scan f d xs old out =
      ((if old then out else QROM.wordXor out (hot (choose f d xs))),
       List.replicate xs.length (false,false),xs.length*stepGates w+2) := by
  induction xs generalizing old out with
  | nil =>
    simp only [scan,List.length_nil,Nat.zero_mul,Nat.zero_add,List.replicate_zero]
    refine Prod.ext ?_ rfl
    funext j
    by_cases e : j = 0
    · subst j; cases old <;> simp [choose,QROM.wordXor,hot]
    · cases old <;> simp [choose,QROM.wordXor,hot,e]
  | cons i is ih =>
    simp only [scan,compareLive_eq,Bool.true_and,Bool.false_xor,Bool.xor_self]
    rw [ih,pulse_eq,(advance_clean old _).2]
    simp only [(advance_clean old _).1,List.length_cons,
      List.replicate_succ,Nat.succ_mul is.length]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · cases old <;> by_cases h : f i = d <;> simp [choose,h]
    · dsimp only; unfold stepGates; omega

def width (p : Profile) := 8*p.secBytes

/-- The two extra gates prepare and clear the constant enable bit. -/
def gates (p : Profile) (u : ℕ) := 2*u*width p + u*stepGates (width p) + 4

/-- Requested digest, equality ladder, two flags per user, the initial
empty-prefix flag and enable. The query, digest bank and answer are live
input and output registers. -/
def scratch (p : Profile) (u : ℕ) := 2*width p + 2*u + 2

structure Result (p : Profile) (u : ℕ) where
  answer : Bits u
  flags : List (Bool × Bool)
  request : Bits (width p)
  work : ℕ

def route (p : Profile) (f : Fin u → Field p) (select out : Bits u) : Result p u :=
  let bank := fun i => bytes _ (f i)
  let users := List.finRange u
  let req := mux bank select users (PortGate.blank _)
  let r := scan bank req users false out
  ⟨r.1,r.2.1,mux bank select users req,1 + users.length * width p +
    r.2.2 + users.length * width p + 1⟩

theorem route_eq (p : Profile) (f : Fin u → Field p) (j : Fin u) (out : Bits u) :
    route p f (hot j) out =
      ⟨QROM.wordXor out (hot (Wire.digestOwner p f (f j))),List.replicate u (false,false),
        PortGate.blank _,gates p u⟩ := by
  have hz (x : Bits (width p)) : QROM.wordXor (PortGate.blank _) x = x := by
    funext i; simp [QROM.wordXor,PortGate.blank]
  simp only [route,mux_eq,scan_eq,List.length_finRange,
    Bool.false_eq_true,↓reduceIte]
  congr 1
  · simp only [width] at hz
    simp only [hz,choose,(bytes p.secBytes).injective.eq_iff,Wire.digestOwner]
  · unfold width; rw [mux_eq,QROM.wordXor_cancel]
  · unfold gates width
    ring

def search (p : Profile) (f : Fin u → Field p) (j : Fin u) (out : Bits u) :=
  (route p f (hot j) out).answer

theorem search_eq (p : Profile) (f : Fin u → Field p) (j : Fin u) (out : Bits u) :
    search p f j out = QROM.wordXor out (hot (Wire.digestOwner p f (f j))) := by
  rw [search,route_eq]

theorem search_inv (p : Profile) (f : Fin u → Field p) (j : Fin u) (out : Bits u) :
    search p f j (search p f j out) = out := by
  rw [search_eq,search_eq,QROM.wordXor_cancel]

theorem linear (p : Profile) (u : ℕ) :
    gates p u = (18*(8*p.secBytes)+10)*u + 4 ∧
    scratch p u = 2*u + 16*p.secBytes + 2 := by
  unfold gates scratch stepGates width
  constructor <;> ring

end
end Frodo.Security.SeedOnly.UniformGate.Owner
