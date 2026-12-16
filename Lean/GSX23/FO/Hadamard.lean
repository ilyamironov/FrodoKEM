import FO.Bits
import FO.Cell

/-!
# Linear-size reflection of a tagged coin cell

Perform one Hadamard on each data qubit, conditional on the occupied flag.
Flip that flag on the all-zero word and undo the Hadamards. The proof
compares amplitudes on arbitrary superpositions, including a blank cell.
-/

noncomputable section
namespace FO.Hadamard

variable {ℓ : ℕ}

/-- A gate acting on an option register. The word-controlled toggle is
expanded into elementary gates below. -/
inductive Gate (ℓ : ℕ) where
  | had (i : Fin ℓ)
  | toggle

private def normH : ℝ := (Real.sqrt 2)⁻¹

private lemma normH_square : normH^2 = 1 / 2 := by
  rw [normH, inv_pow, Real.sq_sqrt (by norm_num), one_div]

private lemma normH_pow (k : ℕ) : normH ^ k = (Real.sqrt ((2:ℝ)^k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ, Real.sqrt_mul (by positivity), mul_inv, normH]

/-- The two entries in each Hadamard row address the same word and
the word that differs only at the specified bit. -/
def flip (i : Fin ℓ) (r : Bits ℓ) : Bits ℓ := Function.update r i (!(r i))

@[simp] lemma flip_self (i : Fin ℓ) (r : Bits ℓ) : flip i r i = !(r i) := by
  simp [flip]

@[simp] lemma flip_twice (i : Fin ℓ) (r : Bits ℓ) : flip i (flip i r) = r := by
  simp [flip, Function.update_idem]

private def sign (b : Bool) : ℝ := if b then -1 else 1

def had (i : Fin ℓ) (u : Vec (Option (Bits ℓ))) : Vec (Option (Bits ℓ))
  | none => u none
  | some r => normH * (sign (r i) * u (some r) + u (some (flip i r)))

def toggle (u : Vec (Option (Bits ℓ))) : Vec (Option (Bits ℓ))
  | none => u (some (bitsZero ℓ))
  | some r => if r = bitsZero ℓ then u none else u (some r)

def step : Gate ℓ → Vec (Option (Bits ℓ)) → Vec (Option (Bits ℓ))
  | .had i => had i
  | .toggle => toggle

def run (s : List (Gate ℓ)) (u : Vec (Option (Bits ℓ))) : Vec (Option (Bits ℓ)) :=
  s.foldl (fun v t => step t v) u

def circuit (ℓ : ℕ) : List (Gate ℓ) :=
  let hs := (List.finRange ℓ).map Gate.had
  hs ++ [.toggle] ++ hs.reverse

lemma circuit_length (ℓ : ℕ) : (circuit ℓ).length = 2*ℓ+1 := by
  simp [circuit]; omega

private def dot (u v : Vec (Option (Bits ℓ))) : ℝ := ∑ j, u j * v j

lemma had_twice (i : Fin ℓ) (u : Vec (Option (Bits ℓ))) : had i (had i u) = u := by
  funext z
  cases z with
  | none => rfl
  | some r =>
    cases hr : r i <;> simp [had, sign, hr] <;>
      linear_combination 2 * u (some r) * normH_square

private lemma had_dot (i : Fin ℓ) (u v : Vec (Option (Bits ℓ))) :
    dot u (had i v) = dot (had i u) v := by
  let e := Function.Involutive.toPerm (flip i) (flip_twice i)
  have he := Equiv.sum_comp e (fun r => u (some r) * v (some (flip i r)))
  change (∑ r, u (some (flip i r)) * v (some (flip i (flip i r)))) = _ at he
  simp only [flip_twice] at he
  rw [dot, dot, Fintype.sum_option, Fintype.sum_option]
  simp only [had, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun r _ => by ring
  · have hh := congrArg (fun d => normH * d) he.symm
    simp only [Finset.mul_sum] at hh
    convert hh using 1
    all_goals exact Finset.sum_congr rfl fun r _ => by ring

private lemma had_sub (i : Fin ℓ) (u v : Vec (Option (Bits ℓ))) (c : ℝ) :
    had i (u - c • v) = had i u - c • had i v := by
  funext z
  cases z with
  | none => rfl
  | some r => simp only [had, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private def pulse (s : List (Fin ℓ)) : Vec (Option (Bits ℓ))
  | none => 1
  | some r => if ∀ j, j ∉ s → r j = false then -(normH ^ s.length) else 0

private lemma had_pulse (s : List (Fin ℓ)) (i : Fin ℓ) (hi : i ∉ s) :
    had i (pulse s) = pulse (i :: s) := by
  funext z
  cases z with
  | none => rfl
  | some r =>
    have h1 : (∀ j, j ∉ s → r j = false) ↔
        r i = false ∧ (∀ j, j ∉ i :: s → r j = false) :=
      ⟨fun h => ⟨h i hi, fun j hj => h j (fun hm => hj (List.mem_cons_of_mem i hm))⟩,
        fun ⟨h,k⟩ j hj => by
          by_cases he : j = i
          · exact he.symm ▸ h
          · exact k j (by simp [he,hj])⟩
    have h2 : (∀ j, j ∉ s → flip i r j = false) ↔
        r i = true ∧ (∀ j, j ∉ i :: s → r j = false) := by
      constructor
      · intro h
        refine ⟨by simpa using h i hi, fun j hj => ?_⟩
        have hn : j ≠ i := by rintro rfl; simp at hj
        simpa [flip,hn] using h j (fun hm => hj (List.mem_cons_of_mem i hm))
      · rintro ⟨h,k⟩ j hj
        by_cases he : j = i
        · subst j; simp [h]
        · simpa [flip,he] using k j (by simp [he,hj])
    simp only [had, pulse, h1, h2, List.length_cons, pow_succ]
    by_cases hh : ∀ j, j ∉ i :: s → r j = false <;>
      cases r i <;> simp only [sign, true_and, false_and, Bool.false_eq_true,
        Bool.true_eq_false, ite_true, ite_false] <;> first | rw [ite_eq_left hh, ite_eq_left hh]; ring | rw [ite_eq_right hh, ite_eq_right hh]; ring

private lemma pulse_all (ℓ : ℕ) : pulse (List.finRange ℓ) = tilt := by
  funext z
  cases z with
  | none => rfl
  | some r =>
    simp [pulse, List.mem_finRange, normH_pow, tilt, Bits]

private lemma toggle_eq (u : Vec (Option (Bits ℓ))) :
    toggle u = u - (dot (pulse []) u) • pulse [] := by
  have h : ∀ r : Bits ℓ, (∀ j, j ∉ ([] : List (Fin ℓ)) → r j = false) ↔ r = bitsZero ℓ :=
    fun _ => by simp [funext_iff,bitsZero]
  have hd : dot (pulse []) u = u none - u (some (bitsZero ℓ)) := by
    rw [dot, Fintype.sum_option]
    simp only [pulse, h, List.length_nil, pow_zero, ite_mul, zero_mul, one_mul]
    simp [sub_eq_add_neg]
  rw [hd]
  funext z
  cases z with
  | none => simp [toggle,pulse]
  | some r =>
    simp only [toggle, pulse, h, List.length_nil, pow_zero, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    split <;> simp_all

private lemma conjugate (s : List (Fin ℓ)) (h : s.Nodup)
    (u : Vec (Option (Bits ℓ))) :
    run (s.map Gate.had ++ [.toggle] ++ (s.map Gate.had).reverse) u =
      u - (dot (pulse s) u) • pulse s := by
  induction s generalizing u with
  | nil => exact toggle_eq u
  | cons i s ih =>
    rw [List.nodup_cons] at h
    have hh := ih h.2 (had i u)
    simp only [run, List.map_cons, List.reverse_cons, List.cons_append, List.append_assoc,
      List.foldl_cons, List.foldl_append, List.foldl_nil, step] at hh ⊢
    rw [hh, had_sub, had_twice, had_dot, had_pulse _ _ h.1]

/-- The circuit realizes the rank-one reflection exactly. -/
theorem run_circuit (u : Vec (Option (Bits ℓ))) :
    run (circuit ℓ) u = reflectCell u := by
  unfold circuit
  rw [conjugate _ (List.nodup_finRange ℓ), pulse_all]
  funext x
  simp only [reflectCell, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]


/-!
## Physical registers and elementary decomposition

A word of ℓ zero scratch qubits records successive prefix conjunctions.
The final conjunction toggles the occupancy flag. Undo each computation
in reverse order, freeing the scratch before the last Hadamard layer.
Each primitive acts on at most three wires.
-/

abbrev Physical (ℓ : ℕ) := Bool × Bits ℓ × Bits ℓ

def encode (u : Vec (Option (Bits ℓ))) : Vec (Physical ℓ) :=
  fun (flag, r, anc) =>
    if anc = bitsZero ℓ then
      if flag then u (some r) else if r = bitsZero ℓ then u none else 0
    else 0

/-- No predecessor means the constant control one. A repeated target
control, never emitted by the compiler, acts trivially. -/
inductive Primitive (ℓ : ℕ) where
  | controlledH (i : Fin ℓ)
  | write (i : Fin ℓ) (prev : Option (Fin ℓ))
  | tag (prev : Option (Fin ℓ))

private def control (anc : Bits ℓ) (prev : Option (Fin ℓ)) : Bool :=
  prev.elim true anc

private def write (i : Fin ℓ) (prev : Option (Fin ℓ)) (r anc : Bits ℓ) : Bits ℓ :=
  if prev = some i then anc else
  Function.update anc i (Bool.xor (anc i) (control anc prev && !(r i)))

private lemma write_twice (i : Fin ℓ) (prev : Option (Fin ℓ)) (r anc : Bits ℓ) :
    write i prev r (write i prev r anc) = anc := by
  by_cases he : prev = some i
  · simp [write, he]
  have hc : control (write i prev r anc) prev = control anc prev := by
    cases prev with
    | none => rfl
    | some j => simp only [Option.some.injEq] at he; simp [control, write, he]
  rw [write, ite_eq_right he, hc]
  simp [write, he, Function.update_idem]

def physicalStep (t : Primitive ℓ) (u : Vec (Physical ℓ)) : Vec (Physical ℓ) :=
  fun (b,r,w) => match t with
  | .controlledH i =>
    if b then normH * (sign (r i) * u (b,r,w) + u (b,flip i r,w)) else u (b,r,w)
  | .write i prev => u (b,r,write i prev r w)
  | .tag prev => u (Bool.xor b (control w prev),r,w)

def physicalRun (s : List (Primitive ℓ)) (u : Vec (Physical ℓ)) : Vec (Physical ℓ) :=
  s.foldl (fun v t => physicalStep t v) u

private def ladder (prev : Option (Fin ℓ)) : List (Fin ℓ) → List (Primitive ℓ)
  | [] => [.tag prev]
  | i::s => .write i prev :: (ladder (some i) s ++ [.write i prev])

private lemma ladder_length (s : List (Fin ℓ)) (prev : Option (Fin ℓ)) :
    (ladder prev s).length = 2 * s.length + 1 := by
  induction s generalizing prev with
  | nil => rfl
  | cons i s ih => simp [ladder, ih]; omega

private lemma ladder_aux (s : List (Fin ℓ)) (i : Fin ℓ) (prev : Option (Fin ℓ))
    (u : Vec (Physical ℓ)) (b : Bool) (r anc : Bits ℓ) :
    physicalRun (ladder prev (i::s)) u (b,r,anc) =
      physicalRun (ladder (some i) s) (physicalStep (.write i prev) u) (b,r,write i prev r anc) := by
  simp only [physicalRun, ladder, List.foldl_cons, List.foldl_append, List.foldl_nil]
  rfl

/-- Even off the clean subspace the scratch word and data word are restored. -/
private lemma ladder_restore (s : List (Fin ℓ)) (prev : Option (Fin ℓ)) (b : Bool)
    (r anc : Bits ℓ) : ∃ b', ∀ u : Vec (Physical ℓ),
    physicalRun (ladder prev s) u (b,r,anc) = u (b',r,anc) := by
  induction s generalizing prev anc with
  | nil => exact ⟨Bool.xor b (control anc prev),fun _ => rfl⟩
  | cons i s ih =>
    obtain ⟨b',hb⟩ := ih (some i) (write i prev r anc)
    refine ⟨b',fun u => ?_⟩
    rw [ladder_aux, hb]
    simp [physicalStep, write_twice]

private lemma ladder_clean (s : List (Fin ℓ)) (hs : s.Nodup)
    (prev : Option (Fin ℓ)) (hp : ∀ j ∈ s, prev ≠ some j)
    (b : Bool) (r anc : Bits ℓ) (hc : ∀ j ∈ s, anc j = false) (u : Vec (Physical ℓ)) :
    physicalRun (ladder prev s) u (b,r,anc) =
      u (Bool.xor b (control anc prev && s.all (fun i => !(r i))),r,anc) := by
  induction s generalizing u prev anc with
  | nil => simp [ladder, physicalRun, physicalStep]
  | cons i s ih =>
    rw [List.nodup_cons] at hs
    have hn (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hs.1 hj
    have hpi := hp i (List.mem_cons_self ..)
    have hpc : control (write i prev r anc) (some i) = (control anc prev && !(r i)) := by
      simp [control, write, hpi, hc i (List.mem_cons_self ..)]
    have hrest (j) (hj : j ∈ s) : write i prev r anc j = false := by
      simp [write,hpi, hn j hj, hc j (List.mem_cons_of_mem i hj)]
    rw [ladder_aux, ih hs.2 (some i) (fun j hj => by simp [(hn j hj).symm]) _
      hrest, hpc, List.all_cons]
    simp only [physicalStep, write_twice, Bool.and_assoc]

private lemma all_zero (r : Bits ℓ) :
    ((List.finRange ℓ).all fun i => !(r i)) = decide (r = bitsZero ℓ) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.mem_finRange, funext_iff, bitsZero]

private lemma ladder_toggle (u : Vec (Option (Bits ℓ))) :
    physicalRun (ladder none (List.finRange ℓ)) (encode u) = encode (toggle u) := by
  funext ⟨b,r,anc⟩
  by_cases hw : anc = bitsZero ℓ
  · subst anc
    rw [ladder_clean _ (List.nodup_finRange ℓ) _ (by simp) _ _ _ (by simp [bitsZero]), all_zero]
    cases b <;> by_cases hr : r = bitsZero ℓ <;> simp [encode, hr, control, toggle]
  · obtain ⟨b',he⟩ := ladder_restore (List.finRange ℓ) none b r anc
    rw [he]
    simp [encode, hw]

private lemma controlled_had (i : Fin ℓ) (u : Vec (Option (Bits ℓ))) :
    physicalStep (.controlledH i) (encode u) = encode (had i u) := by
  funext ⟨b,r,anc⟩
  cases b <;> by_cases hw : anc = bitsZero ℓ <;> simp [physicalStep, encode, hw, had]

def expand : Gate ℓ → List (Primitive ℓ)
  | .had i => [.controlledH i]
  | .toggle => ladder none (List.finRange ℓ)

def elementary (ℓ : ℕ) := (circuit ℓ).flatMap expand

lemma physical_run (s : List (Gate ℓ)) (u : Vec (Option (Bits ℓ))) :
    physicalRun (s.flatMap expand) (encode u) = encode (run s u) := by
  induction s generalizing u with
  | nil => rfl
  | cons t s ih =>
    have he : physicalRun (expand t) (encode u) = encode (step t u) := by
      cases t with
      | had i => exact controlled_had i u
      | toggle => exact ladder_toggle u
    unfold physicalRun at he
    simp only [run, physicalRun, List.flatMap_cons, List.foldl_append, List.foldl_cons, he]
    exact ih _

/-- The total number of controlled Hadamards, controlled-NOTs and
Toffoli gates, including uncomputation. -/
theorem elementary_length (ℓ : ℕ) : (elementary ℓ).length = 4*ℓ+1 := by
  have h (s : List (Fin ℓ)) : ((s.map Gate.had).flatMap expand).length = s.length := by
    induction s <;> simp_all [expand]
  simp only [elementary,circuit,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.length_append,h,← List.map_reverse,List.length_reverse,
    List.length_finRange,expand,ladder_length]
  omega

/-- Exact implementation in the tagged word encoding, with no residual
entanglement in the ancillas. -/
theorem physical_correct (u : Vec (Option (Bits ℓ))) :
    physicalRun (elementary ℓ) (encode u) = encode (reflectCell u) := by
  rw [elementary, physical_run, run_circuit]


/-!
## Isometries and coherent control
-/

theorem mass_encode (u : Vec (Option (Bits ℓ))) : mass (encode u) = mass u := by
  unfold mass
  rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Fintype.sum_prod_type, encode, ite_pow, add_comm]

private lemma had_pair (i : Fin ℓ) (r w : Bits ℓ) (u : Vec (Physical ℓ)) :
    (physicalStep (.controlledH i) u (true,r,w))^2 +
    (physicalStep (.controlledH i) u (true,flip i r,w))^2 =
    (u (true,r,w))^2 + (u (true,flip i r,w))^2 := by
  cases e : r i <;> simp [physicalStep,sign,e,mul_pow,normH_square] <;> ring

private lemma sum_flip (i : Fin ℓ) (u : Vec (Physical ℓ)) :
    (∑ r, ∑ w, (u (true,flip i r,w))^2) = ∑ r, ∑ w, (u (true,r,w))^2 :=
  Equiv.sum_comp (Function.Involutive.toPerm (flip i) (flip_twice i))
    (fun r => ∑ w, (u (true,r,w))^2)

private lemma physHad_mass (i : Fin ℓ) (u : Vec (Physical ℓ)) :
    mass (physicalStep (.controlledH i) u) = mass u := by
  let v := physicalStep (.controlledH i) u
  have h : (∑ r, ∑ w, (v (true,r,w))^2) + (∑ r, ∑ w, (v (true,flip i r,w))^2) =
    (∑ r, ∑ w, (u (true,r,w))^2) + (∑ r, ∑ w, (u (true,flip i r,w))^2) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ => had_pair i r w u
  rw [sum_flip, sum_flip] at h
  change mass v = mass u
  simp only [mass, Fintype.sum_prod_type, Fintype.sum_bool]
  exact congrArg (· + (∑ r, ∑ w, (u (false,r,w))^2)) (by linarith only [h])

theorem physicalStep_iso (t : Primitive ℓ) : Iso (physicalStep t) := by
  constructor
  · intro u v
    funext ⟨b,r,w⟩
    cases t with
    | controlledH i =>
      cases b
      · rfl
      · simp [physicalStep]; ring
    | _ => rfl
  · intro u
    cases t with
    | controlledH i => exact physHad_mass i u
    | write i prev =>
      let f : Physical ℓ → Physical ℓ := fun (b,r,w) => (b,r,write i prev r w)
      have h : Function.Involutive f := by rintro ⟨b,r,w⟩; simp [f,write_twice]
      exact Equiv.sum_comp (h.toPerm f) (fun z => u z ^ 2)
    | tag prev =>
      let f : Physical ℓ → Physical ℓ := fun (b,r,w) => (Bool.xor b (control w prev),r,w)
      have h : Function.Involutive f := by rintro ⟨b,r,w⟩; simp [f]
      exact Equiv.sum_comp (h.toPerm f) (fun z => u z ^ 2)

theorem physicalRun_iso (s : List (Primitive ℓ)) : Iso (physicalRun s) := by
  induction s with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons t s ih => exact ih.comp (physicalStep_iso t)

variable {W : Type}

/-- A dedicated classical-basis control wire may itself be in superposition.
Each controlled primitive then touches at most four wires. -/
def controlledStep (t : Primitive ℓ) (u : Vec (Bool × W × Physical ℓ)) :
    Vec (Bool × W × Physical ℓ) :=
  fun (b,w,z) => if b then physicalStep t (fun z' => u (b,w,z')) z else u (b,w,z)

def controlledRun (s : List (Primitive ℓ)) (u : Vec (Bool × W × Physical ℓ)) :
    Vec (Bool × W × Physical ℓ) :=
  s.foldl (fun v t => controlledStep t v) u

def encodeControlled (u : Vec (Bool × W × Option (Bits ℓ))) :
    Vec (Bool × W × Physical ℓ) :=
  fun (b,w,z) => encode (fun r => u (b,w,r)) z

def controlledReflection (u : Vec (Bool × W × Option (Bits ℓ))) :
    Vec (Bool × W × Option (Bits ℓ)) :=
  fun (b,w,r) => if b then reflectCell (fun j => u (b,w,j)) r else u (b,w,r)

private lemma controlledRun_apply (s : List (Primitive ℓ)) (u : Vec (Bool × W × Physical ℓ))
    (b : Bool) (w : W) (z : Physical ℓ) :
    controlledRun s u (b,w,z) =
      if b then physicalRun s (fun x => u (b,w,x)) z else u (b,w,z) := by
  induction s generalizing u with
  | nil => cases b <;> rfl
  | cons t s ih =>
    rw [show controlledRun (t::s) u = controlledRun s (controlledStep t u) from rfl, ih]
    cases b <;> rfl

theorem controlled_correct (u : Vec (Bool × W × Option (Bits ℓ))) :
    controlledRun (elementary ℓ) (encodeControlled u) =
      encodeControlled (controlledReflection u) := by
  funext ⟨b,w,z⟩
  rw [controlledRun_apply]
  cases b with
  | false => rfl
  | true => exact congrFun (physical_correct (fun r => u (true,w,r))) z

end FO.Hadamard
