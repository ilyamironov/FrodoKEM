import FO.Tape

/-!
A reversible compiler for fixed-length suffix scans.  The input is read
only. A history register is reserved for every suffix, including the empty
suffix. Gates touch an individual target selected by the caller and can
use the next suffix as a control. Inverses occur in reverse order after
the controlled output writes, restoring all history registers.
-/
noncomputable section
namespace FO.Poly.Rev
variable {B X Y U V : Type} {q : ℕ}

abbrev History (B : Type) (q : ℕ) := Fin (q+1) → B
abbrev Gates (B : Type) := List (Equiv.Perm B)

def run (s : Gates B) (u : B) : B := s.foldl (fun z p => p z) u

@[simp] theorem run_nil (u : B) : run [] u = u := rfl

@[simp] theorem run_cons (p : Equiv.Perm B) (s : Gates B) (u : B) :
    run (p::s) u = run s (p u) := rfl

@[simp] theorem run_append (s t : Gates B) (u : B) :
    run (s ++ t) u = run t (run s u) := List.foldl_append

theorem run_inverse (s : Gates B) (u : B) :
    run (s.reverse.map Equiv.symm) (run s u) = u := by
  induction s generalizing u with
  | nil => rfl
  | cons p t ih =>
    rw [List.reverse_cons, List.map_append, run_append, run_cons, ih]
    simp

theorem run_map (s : Gates U) (p : Equiv.Perm U → Equiv.Perm V)
    (f : U → V) (hf : ∀ a u, p a (f u) = f (a u)) (u : U) :
    run (s.map p) (f u) = f (run s u) := by
  induction s generalizing u with
  | nil => rfl
  | cons a s ih => simp only [List.map_cons, run_cons, hf, ih]

/-- Each gate in the list acts on the second register with a common
read-only control. -/
def controlled (k : U → Equiv.Perm V) : Equiv.Perm (U × V) :=
  Equiv.prodCongrRight k

theorem run_control (s : List (U → Equiv.Perm V)) (u : U) (v : V) :
    run (s.map controlled) (u,v) = (u, run (s.map (· u)) v) := by
  induction s generalizing v with
  | nil => rfl
  | cons k s ih =>
    simp only [List.map_cons, run_cons]
    exact ih _

def consHist (x : B) (t : Fin q → B) : Fin (q+1) → B :=
  Fin.cons (α:=fun _ => B) x t

def tailHist (t : Fin (q+1) → B) : Fin q → B := fun i => t i.succ

@[simp] lemma head_cons (x : B) (t : Fin q → B) : consHist x t 0 = x :=
  Fin.cons_zero (α:=fun _ => B) x t

@[simp] lemma tail_cons (x : B) (t : Fin q → B) : tailHist (consHist x t) = t :=
  Fin.tail_cons (α:=fun _ => B) x t

@[simp] lemma cons_tail (t : Fin (q+1) → B) : consHist (t 0) (tailHist t) = t :=
  Fin.cons_self_tail (α:=fun _ => B) t

def liftTail (p : Equiv.Perm (Fin q → B)) : Equiv.Perm (Fin (q+1) → B) where
  toFun t := consHist (t 0) (p (tailHist t))
  invFun t := consHist (t 0) (p.symm (tailHist t))
  left_inv t := by simp
  right_inv t := by simp

def write (p : (Fin q → B) → Equiv.Perm B) : Equiv.Perm (Fin (q+1) → B) where
  toFun t := consHist (p (tailHist t) (t 0)) (tailHist t)
  invFun t := consHist ((p (tailHist t)).symm (t 0)) (tailHist t)
  left_inv t := by simp
  right_inv t := by simp

lemma run_tail (s : Gates (Fin q → B)) (x : B) (t : Fin q → B) :
    run (s.map liftTail) (consHist x t) = consHist x (run s t) :=
  run_map s liftTail (consHist x) (by intro a u; simp [liftTail]) _

lemma run_write (s : List ((Fin q → B) → Equiv.Perm B)) (x : B) (t : Fin q → B) :
    run (s.map write) (consHist x t) = consHist (run (s.map (· t)) x) t := by
  induction s generalizing x with
  | nil => rfl
  | cons p s ih =>
    have h : write p (consHist x t) = consHist (p t x) t := by simp [write]
    simp only [List.map_cons, run_cons, h, ih]

def forward (base : Gates B) (next : X → List (B → Equiv.Perm B)) :
    {n : ℕ} → (Fin n → X) → Gates (History B n)
  | 0, _ => base.map (fun p => write (fun _ => p))
  | n+1, t => (forward base next (tailHist t)).map liftTail ++
      (next (t 0)).map (fun p => write (fun h : History B n => p (h 0)))

lemma forward_length (base : Gates B) (next : X → List (B → Equiv.Perm B))
    (t : Fin q → X) (k : ℕ) (h : ∀ a, (next a).length = k) :
    (forward base next t).length = base.length + q*k := by
  induction q with
  | zero => simp [forward]
  | succ q ih =>
    rw [forward, List.length_append, List.length_map, List.length_map, ih,
        h, Nat.succ_mul, Nat.add_assoc]

lemma run_step (s : List (B → Equiv.Perm B)) (x : B) (t : History B q) :
    run (s.map (fun p => write (fun h : History B q => p (h 0)))) (consHist x t) =
      consHist (run (s.map (· (t 0))) x) t := by
  simpa only [List.map_map, Function.comp_def] using
    run_write (s.map (fun p => fun h : History B q => p (h 0))) x t

lemma forward_head (base : Gates B) (next : X → List (B → Equiv.Perm B))
    (t : Fin q → X) (z b : B) (f : X → B → B)
    (hbase : run base z = b) (hnext : ∀ x u, run ((next x).map (· u)) z = f x u) :
    run (forward base next t) (fun _ => z) 0 = (List.ofFn t).foldr f b := by
  induction q with
  | zero =>
    have h := run_write (base.map (fun p => fun _ : Fin 0 → B => p)) z (fun _ => z)
    have hz : (fun _ : Fin (0+1) => z) = consHist z (fun _ => z) :=
      (cons_tail (fun _ : Fin 1 => z)).symm
    simp only [List.map_map, Function.comp_def] at h
    rw [show (base.map (fun x => x)) = base from List.map_id base] at h
    rw [forward, hz, h, head_cons, hbase, List.ofFn_zero, List.foldr_nil]
  | succ q ih =>
    have hz : (fun _ : Fin (q+1+1) => z) = consHist z (fun _ => z) :=
      (cons_tail (fun _ : Fin (q+1+1) => z)).symm
    rw [forward, hz, run_append, run_tail, run_step, head_cons, hnext, ih,
      List.ofFn_succ, List.foldr_cons]
    rfl

def left (p : Equiv.Perm U) : Equiv.Perm (U × V) := p.prodCongr (Equiv.refl _)
def right (p : Equiv.Perm V) : Equiv.Perm (U × V) := (Equiv.refl _).prodCongr p

lemma run_left (s : Gates U) (u : U) (v : V) :
    run (s.map left) (u,v) = (run s u,v) :=
  run_map s left (fun x => (x,v)) (fun _ _ => rfl) u

lemma run_right (s : Gates V) (u : U) (v : V) :
    run (s.map right) (u,v) = (u,run s v) :=
  run_map s right (fun x => (u,x)) (fun _ _ => rfl) v

def scan (base : Gates B) (next : X → List (B → Equiv.Perm B))
    (out : List (B → Equiv.Perm Y)) (t : Fin q → X) : Gates (History B q × Y) :=
  let fwd := (forward base next t).map (left (V:=Y))
  fwd ++ out.map (fun p => controlled (fun h : History B q => p (h 0))) ++
    fwd.reverse.map Equiv.symm

lemma scan_length (base : Gates B) (next : X → List (B → Equiv.Perm B))
    (out : List (B → Equiv.Perm Y)) (t : Fin q → X) (k : ℕ) (h : ∀ a, (next a).length = k) :
    (scan base next out t).length = 2 * (base.length + q * k) + out.length := by
  simp only [scan, List.length_append, List.length_map, List.length_reverse, forward_length _ _ _ k h]
  omega

theorem scan_correct (base : Gates B) (next : X → List (B → Equiv.Perm B))
    (out : List (B → Equiv.Perm Y)) (t : Fin q → X) (z b : B) (f : X → B → B)
    (hbase : run base z = b) (hnext : ∀ x u, run ((next x).map (· u)) z = f x u)
    (y : Y) :
    run (scan base next out t) (fun _ => z,y) =
      (fun _ => z,run (out.map (· ((List.ofFn t).foldr f b))) y) := by
  let fwd := (forward base next t).map (left (V:=Y))
  let a := run (forward base next t) (fun _ => z)
  let y' := run (out.map (· (a 0))) y
  have h := run_control (out.map (fun p => fun h : History B q => p (h 0))) a y
  simp only [List.map_map, Function.comp_def] at h
  have h₁ : run (List.map left (forward base next t)) (fun _ => z,y) = (a,y) := run_left _ _ _
  have h₂ : run (List.map left (forward base next t)) (fun _ => z,y') = (a,y') := run_left _ _ _
  rw [scan,run_append,run_append,h₁,h]
  have inv := run_inverse fwd (fun _ => z, y')
  rw [show run fwd (fun _ => z,y') = (a,y') from h₂] at inv
  have ha : a 0 = (List.ofFn t).foldr f b := forward_head base next t z b f hbase hnext
  rw [← ha]
  exact inv

end FO.Poly.Rev
