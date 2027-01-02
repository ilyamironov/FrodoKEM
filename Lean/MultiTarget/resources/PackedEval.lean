import StageKeys
import BitUnwire

/-! A history-driven readout.  Until the last test the controller uses only
the public packet and the supplied record.  In particular, a selected reply
on a continuing path does not require the digest or pre-key oracle.  The
denial log holds one entry per issuance, with no ciphertext-indexed array. -/
namespace Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Simulation UniformCircuit
open Frodo.KEM (Profile)
open Games Rewind Compact MatrixOracle.Demand.Binary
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

abbrev Public (p : Profile) (u c : ℕ) := Slot u c → Cipher p × Field p

def packet (V : View p u c) : Public p u c :=
  fun j => ((V.body j,V.salt j),V.ret j)

abbrev Entry (p : Profile) (u : ℕ) := Fin u × Cipher p

def entryBits (a : Entry p u) :=
  List.ofFn (fun i : Fin u => decide (i = a.1)) ++
    ((Figure5Profile.wire p).ct a.2.1 ++ Figure5Wire.field a.2.2)

def entryWidth (p : Profile) (u : ℕ) := u + (8*bodyBytes p + 8*p.saltBytes)

theorem entry_length (a : Entry p u) : (entryBits a).length = entryWidth p u := by
  have len : ((Figure5Profile.wire p).ct a.2.1).length = 8*bodyBytes p :=
    Figure5Wire.field_length _
  simp [entryBits,entryWidth,len,Figure5Wire.field_length]

theorem entry_inj : Function.Injective (entryBits (p:=p) (u:=u)) := by
  rintro ⟨i,b,s⟩ ⟨j,d,t⟩ h
  simp only [entryBits] at h
  have a := congrArg (List.take u) h
  have b' := congrArg (List.drop u) h
  simp only [List.take_left' (by simp : (List.ofFn (fun k : Fin u => decide (k = i))).length = u),
    List.take_left' (by simp : (List.ofFn (fun k : Fin u => decide (k = j))).length = u)] at a
  have ij := congrFun (List.ofFn_injective a) i
  simp only [decide_true,true_eq_decide_iff] at ij
  simp only [List.drop_left' (by simp : (List.ofFn (fun k : Fin u => decide (k = i))).length = u),
    List.drop_left' (by simp : (List.ofFn (fun k : Fin u => decide (k = j))).length = u)] at b'
  have eq := congrArg (divide (8*bodyBytes p)) b'
  rw [divide_eq (show ((Figure5Profile.wire p).ct b).length = 8*bodyBytes p from
    Figure5Wire.field_length _), divide_eq (show ((Figure5Profile.wire p).ct d).length =
    8*bodyBytes p from Figure5Wire.field_length _)] at eq
  have bd := congrArg (readBody p) (Prod.mk.inj eq).1
  have st := congrArg (Figure5Wire.decodeField p.saltBytes) (Prod.mk.inj eq).2
  simp only [readBody_body,Option.some.injEq] at bd
  simp at st
  rw [ij,bd,st]

/-- Each output compares one pair of bits and conjoins a Boolean. -/
def compareBits : List Bool → List Bool → Bool
  | [], [] => true
  | a::xs, b::ys => (decide (a = b) && compareBits xs ys)
  | _, _ => false

theorem compareBits_ok (x y : List Bool) : compareBits x y = true ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [compareBits]
  | cons a x ih => cases y <;> simp [compareBits,ih]

def hits (log : List (Entry p u)) (i : Fin u) (ct : Cipher p) : Bool :=
  log.any fun a => compareBits (entryBits a) (entryBits (i,ct))

theorem hits_cons (a : Entry p u) (xs) (i : Fin u) (ct : Cipher p) :
    hits (a::xs) i ct = (decide ((a.1,a.2.1,a.2.2) = (i,ct.1,ct.2)) || hits xs i ct) := by
  have eq : compareBits (entryBits a) (entryBits (i,ct)) =
      decide ((a.1,a.2.1,a.2.2) = (i,ct.1,ct.2)) := by
    apply Bool.eq_iff_iff.mpr
    rw [compareBits_ok,entry_inj.eq_iff,decide_eq_true_eq]
  exact (List.any_cons).trans (congrArg (· || hits xs i ct) eq)

structure Store (p : Profile) (u c : ℕ) where
  count : Fin u → Fin (c+1)
  issued : List (Entry p u)
  index : Option ℕ
  log : List (Tag p)

def Store.head (s : Store p u c) : Head p u c :=
  ⟨fun i => (s.count i).val,hits s.issued,s.index,s.log⟩

def Store.add (s : Store p u c) (j : Slot u c) (ct : Cipher p) : Store p u c :=
  {s with
    count := fun a => if a = j.1 then j.2.succ else s.count a
    issued := (j.1,ct)::s.issued}

def Store.bump (s : Store p u c) (ys : List (Tag p)) : Store p u c :=
  {s with index := s.index.map Nat.pred,log := ys}

theorem add_head (s : Store p u c) (j : Slot u c) (ct : Cipher p) :
    (s.add j ct).head = {s.head with
      count := fun a => if a = j.1 then j.2.val + 1 else s.head.count a
      blocked := fun a z => decide ((j.1,ct.1,ct.2) = (a,z.1,z.2)) || s.head.blocked a z} := by
  simp only [Store.add,Store.head]
  congr 1
  · funext a
    split <;> rfl
  · funext a z
    exact hits_cons _ _ _ _

/-- A query is deferred to the terminal test. -/
inductive Decision (p : Profile) (w u : ℕ)
  | reject
  | result (j : Fin (w+1))
  | transform
  | request (i : Fin u) (ct : Cipher p) (x : Option (Derive p))

def resolve (V : View p u c) : Decision p w u → Cut p w
  | .reject => .reject
  | .result j => .result j
  | .transform => .transform
  | .request i ct x =>
    let d := V.pk i
    let a := x.map fun v => (d,v.2.1,ct.2)
    .request ⟨a,some (ct.1,ct.2,(a.map V.tables.pre).getD (V.tables.fallback i))⟩

abbrev State (p : Profile) (w u c : ℕ) :=
  (Cursors p w u × Store p u c) ⊕ Decision p w u

def logical (V : View p u c) : State p w u c → Status p w u c
  | .inr y => .inr (resolve V y)
  | .inl (r,s) => .inl (r,s.head)

variable [NeZero u]

def perform (d : Public p u c) (op : Opcode p) (r : Cursors p w u)
    (s : Store p u c) : Command p w u → State p w u c
  | .idle | .gate _ | .expand => .inl (updateState op r (idle p),s)
  | .transform =>
    if s.index = some 0 then .inr .transform
    else .inl (updateState op r (idle p),s.bump s.log)
  | .observe _ => match s.log.head? with
    | some (.bit b) => .inl (updateState op r (b,(idle p).2),{s with log := s.log.tail})
    | _ => .inr .reject
  | .challenge i =>
    if room : (s.count i).val < c then
      let j : Slot u c := (i,⟨_,room⟩)
      let a := d j
      .inl (updateState op r (false,challengeBits a),s.add j a.1)
    else .inr .reject
  | .submit i ct =>
    if hits s.issued i ct then .inl (updateState op r (false,decapBits none),s) else
    match s.log.head? with
    | some (.selection x) =>
      if s.index = some 0 then .inr (.request i ct x)
      else match s.log.tail.head? with
        | some (.reply v) =>
          .inl (updateState op r (false,decapBits (some v)),s.bump s.log.tail.tail)
        | _ => .inr .reject
    | _ => .inr .reject

def step (d : Public p u c) (op : Opcode p) : State p w u c → State p w u c
  | .inr y => .inr y
  | .inl (r,s) => perform d op r s (dispatch r op)

def done : State p w u c → Decision p w u
  | .inr y => y
  | .inl (r,s) => if s.index = none then .result r.target else .reject

def run (d : Public p u c) : List (Opcode p) → State p w u c → Decision p w u
  | [], z => done z
  | op::ops, z => run d ops (step d op z)


variable (V : View p u c)

theorem perform_ok (op : Opcode p) (r : Cursors p w u) (s : Store p u c)
    (g : Command p w u) :
    logical V (perform (packet V) op r s g) =
      commit op r s.head (choose (decide (s.head.index = some 0)) (front s.head)
        (fetch V s.head g) g) := by
  cases g with
  | idle | gate | expand => rfl
  | transform =>
    by_cases e : s.index = some 0 <;>
      simp [perform,logical,resolve,choose,Store.head,e,commit,after,Store.bump]
  | observe i =>
    rcases e : s.log.head? with _|(_|_|_) <;>
      simp [perform,logical,resolve,choose,Store.head,front,e,commit]
  | challenge i =>
    by_cases room : (s.count i).val < c
    · have room' : s.head.count i < c := room
      simp only [perform,room,dite_true,logical,add_head,fetch,room',packet,choose,commit]
      rfl
    · have room' : ¬ s.head.count i < c := room
      simp only [perform,room,dite_false,logical,resolve,fetch,room',choose,commit]
  | submit i ct =>
    cases d : hits s.issued i ct
    · rcases e : s.log.head? with _|(_|x|_) <;>
        simp only [perform,d,Bool.false_eq_true,ite_false,e,fetch,choose,Store.head,
          front,logical,resolve,commit]
      by_cases z : s.index = some 0
      · cases x <;> simp [z]
      · rcases t : s.log.tail.head? with _|(_|_|_) <;>
          simp [z,after,Store.bump]
    · simp [perform,d,logical,commit,choose,fetch,Store.head]

theorem step_ok (op : Opcode p) (y : State p w u c) :
    logical V (step (packet V) op y) = advance V op (logical V y) := by
  rcases y with ⟨r,s⟩ | j
  · rw [step,perform_ok,logical,advance]
    simp only [action,key,sample_exact]
  · rfl

theorem run_ok (ops : List (Opcode p)) (y : State p w u c) :
    resolve V (run (packet V) ops y) = replay V ops (logical V y) := by
  induction ops generalizing y with
  | nil =>
    rcases y with ⟨r,s⟩|j
    · cases e : s.index <;> simp [run,done,resolve,replay,logical,finish,Store.head,e]
    · rfl
  | cons op ops ih => rw [run,ih,step_ok,replay]

def beginAt (w u c : ℕ) [NeZero u] (i : Option ℕ) (xs : List (Tag p)) : State p w u c :=
  .inl (start p w u,⟨fun _ => 0,[],i,xs⟩)

def select (d : Public p u c) (ops : List (Opcode p)) (i : Option ℕ)
    (x : Physical.Label p w n) : Decision p w u :=
  run d ops (beginAt w u c i (tags n x))

theorem select_ok (ops : List (Opcode p)) (i : Option ℕ) (x : Physical.Label p w n) :
    resolve V (select (packet V) ops i x) =
      scan V (compile w u ops) (bits (start p w u)) (headOf V Hist.empty [] i x) := by
  rw [select,run_ok]
  exact replay_eq V ops _ _

open QuantumChallengeCell PrivateCoins Assembly MatrixOracle Routed RewindAmplify Wire
variable [LinearOrder (Derive p)]
local instance (priority := 2000) : Fintype (DB (Derive p) (Seed p)) :=
  letI : DecidableEq (Derive p) := Classical.typeDecidableEq _
  inferInstance

theorem select_test (ops : List (Opcode p)) (i : Option ℕ) (x : Physical.Label p w n)
    (T : Table p) (g : G₁ p) (m : Slot u c → Field p) (b : Field p) :
    result V m b x (resolve V (select (packet V) ops i x)) = true ↔
      Control.Structural.test m ((Transport.realize V (source u c T g ops w) []).lower b)
        n i x := by
  rw [select_ok]
  exact scan_ok V m b T g _ _ _ _ _ _

def rows (z : Packet p u c) : Public p u c :=
  fun j => ((z.1.body j,z.1.salt j),z.1.pads.2 j)

theorem rows_packet (z : Packet p u c) (h : Tape p) (T : Table p) :
    rows z = packet (Stage.context z h T) := rfl

variable {users work : ℕ → ℕ} (a : Family p users work) (l : ℕ)
    [NeZero (users l)] (cap : ℕ) [NeZero cap]
    (z : Packet p (users l) cap) (h : Tape p) (T : Table p)
    (m : Slot (users l) cap → Field p)

def checked (i : Option ℕ) (x : Physical.Label p (work l) n) : Bool :=
  let v := Stage.context z h T
  let y := select (rows z) (output a l z.1.keys) i x
  result v m (Classical.arbitrary _) x (resolve v y)

theorem checked_iff (i : Option ℕ) (x : Physical.Label p (work l) n) :
    checked a l cap z h T m i x = true ↔
      Control.Structural.test m (Joint.programs a l cap z h T).tree n i x := by
  unfold checked
  rw [rows_packet z h T,select_test _ _ _ _ T (splitTape p h).1]
  change Control.Structural.test m ((Transport.realize (Stage.context z h T)
    (program a l cap z.1.keys T (splitTape p h).1) []).lower (Classical.arbitrary _)) n i x ↔ _
  rw [generated]
  rfl

end
end Frodo.Security.SeedOnly.UniformGate.Source.Adaptive.Readout.Packed
