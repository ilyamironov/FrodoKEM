import RoutePrintFrame
import UniformControl
import PhysDecode
import QAssembler

/-! Compile a stream of public source opcodes directly into assembler
tokens. The general construction accepts any fixed finite transducer.
For the straight-line decoder the state is the existing cursor record.
The agreement theorem requires successful decoding, including the final
readout index. It makes no assertion for rejected interactive programs. -/
namespace Frodo.Security.SeedOnly.UniformGate.Routed.OpcodePrinter
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture Rewind
open Simulation PrivateCoins Assembly UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u v : ℕ → ℕ} {w : ℕ}
open Source (Cursors Opcode Family)
open Source.Translate (decode next spill Command)
open Assembler (instruction ins literal)

def translate {S : Type} [Fintype S] (a : Family p u v)
    (d : Transducer S (Opcode p) (Token p)) :
    Uniform (fun _ => sourceInput)
      (fun n pk => d.stream d.start (a.code n pk)) :=
  a.uniform.transduce d

def expand (a : Family p u v) (f : Opcode p → List (Op p (w+1))) :
    Uniform (fun _ => sourceInput)
      (fun n pk => ins ((a.code n pk).flatMap f)) :=
  let m := a.uniform.flatMap (fun op => ins (f op))
  ⟨m.machine,m.time,m.polynomial,fun n pk => by
    simp only [ins,List.flatMap_assoc]
    exact m.generates n pk⟩

abbrev Cursor (p : Profile) (w : ℕ) := Cursors p w 1
abbrev Event (p : Profile) := Opcode p ⊕ Bool

def finish (p : Profile) (i : Fin (w+1)) : List (Token p) :=
  [literal .reset,literal .tail] ++ Assembler.move (w:=spill p+w) (Fin.natAdd (spill p) i) 0 0

def change (r : Cursor p w) : Event p → Cursor p w
  | .inr _ => r
  | .inl op =>
    if r.skip then {r with skip := false}
    else (next r op).elim r Prod.snd

def output (r : Cursor p w) : Event p → List (Token p)
  | .inr false => [literal .boot]
  | .inr true => finish p r.target
  | .inl op =>
    if r.skip then []
    else (next r op).elim [] (fun a => ins (w:=spill p+w) (a.1.toList.map (Source.Translate.emit p)))

def decoder (p : Profile) (w : ℕ) : Transducer (Cursor p w) (Event p) (Token p) :=
  Transducer.finite (Source.start p w 1) change output

def listing (p : Profile) (a : List (Command w) × Fin (w+1)) :
    Assembler.Listing p (spill p+w) :=
  ⟨a.1.map (Source.Translate.emit p),[],[],Fin.natAdd (spill p) a.2⟩

theorem rest (xs : List (Opcode p)) (r : Cursor p w)
    (ys : List (Command w)) (i : Fin (w+1)) (ok : decode xs r = some (ys,i)) :
    (decoder p w).stream r (xs.map Sum.inl ++ [Sum.inr true]) =
      ins (w:=spill p+w) (ys.map (Source.Translate.emit p)) ++ finish p i := by
  induction xs generalizing r ys i with
  | nil =>
    simp only [decode,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [Transducer.stream,decoder,Transducer.finite,output,ins]
  | cons op xs ih =>
    rw [decode] at ok
    rw [List.map_cons,List.cons_append,Transducer.stream]
    change output r (.inl op) ++ (decoder p w).stream (change r (.inl op)) _ = _
    split at ok
    · rename_i skip
      rw [change,output,ite_eq_left skip,ite_eq_left skip,List.nil_append]
      exact ih _ _ _ ok
    · rename_i skip
      rw [change,output,ite_eq_right skip,ite_eq_right skip]
      cases hn : next r op with
      | none => simp [hn] at ok
      | some pair =>
        obtain ⟨cmd,s⟩ := pair
        cases hd : decode xs s with
        | none => simp [hn,hd] at ok
        | some pair =>
          obtain ⟨tail,z⟩ := pair
          simp [hn,hd] at ok
          obtain ⟨rfl,rfl⟩ := ok
          simp only [Option.elim_some,ih s _ _ hd,List.map_append,ins,List.flatMap_append,
            List.append_assoc]

theorem assembled (xs : List (Opcode p)) (a : List (Command w) × Fin (w+1))
    (ok : decode xs (Source.start p w 1) = some a) :
    (decoder p w).stream (decoder p w).start (UniformCircuit.Frame.framed xs) =
      Assembler.emit (listing p a) := by
  rw [UniformCircuit.Frame.framed,Transducer.stream]
  change [literal .boot] ++ (decoder p w).stream (Source.start p w 1) _ = _
  rw [rest xs _ a.1 a.2 ok]
  simp [Assembler.emit,listing,Assembler.segments,finish,ins]

variable (a : Family p u (fun _ => w))
    (plan : ∀ n, (Fin (u n) → Pub p) → List (Command w) × Fin (w+1))
    (ok : ∀ n pk, decode (a.code n pk) (Source.start p w 1) = some (plan n pk))

def printer : Uniform (fun _ => sourceInput)
    (fun n pk => Assembler.emit (listing p (plan n pk))) :=
  let m := a.uniform.frame.transduce (decoder p w)
  ⟨m.machine,m.time,m.polynomial,fun n pk => by
    rw [← assembled (a.code n pk) _ (ok n pk)]; exact m.generates n pk⟩

theorem parsed (n : ℕ) (pk : Fin (u n) → Pub p) :
    let m := printer a plan ok
    parse (spill p+w) (m.machine.run n (sourceInput pk) (m.time n)).output =
      Assembler.script (listing p (plan n pk)) := by
  dsimp only
  rw [((printer a plan ok).generates n pk).2,Assembler.parse_emit]

/-- The equality concerns the actual machine output and parser. The
single-user transducer works for all nonempty source user counts. -/
theorem sound (n : ℕ) [NeZero (u n)] (pk : Fin (u n) → Pub p)
    (T : Table p) (h : PrivateCoins.Tape p) :
    let m := printer a plan ok
    let script := parse (spill p+w) (m.machine.run n (sourceInput pk) (m.time n)).output
    let e := Source.Translate.reorder p w
    (a.strategy n T).play pk =
      Source.Translate.transcript T (plan n pk).2 (plan n pk).1 ∧
    BasisGate (Source.Translate.layout e) (Source.Translate.eval T (plan n pk).1)
      (gate h T script.boot) ∧
    script.boot.leaves ≤ a.uniform.time n + 1 ∧
    (∀ x, e x ∈ script.event ↔ x.2.2.2 (plan n pk).2 = true) := by
  dsimp only
  rw [parsed]
  have success := (Physical.decode_users (a.code n pk) w (u n)).trans (ok n pk)
  have dec := Source.Translate.decoded T h (a.code n pk) (Source.start p w (u n))
    (plan n pk).1 (plan n pk).2 success
  exact ⟨dec.1,dec.2.1,dec.2.2.1.trans (Nat.succ_le_succ (a.uniform.length n pk)),dec.2.2.2⟩

private theorem pulses {A : Type} (k : ℕ) (l : List A) :
    l.flatMap (fun _ => List.replicate k true) = List.replicate (l.length*k) true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm,List.replicate_add]

/-- Print the exact time certificate. Reuse the source's unary bound
machine and expand each pulse, including both framing ticks. -/
def clock : Uniform (fun _ (_ : Unit) => [])
    (fun n _ => List.replicate ((printer a plan ok).time n) true) :=
  let g := a.boundGen.frame.flatMap (fun _ => List.replicate ((decoder p w).width+2) true)
  ⟨g.machine,g.time,g.polynomial,fun n z => by
    have h := g.generates n z
    rw [pulses,UniformCircuit.Frame.framed,List.length_cons,List.length_append,List.length_map,
      List.length_replicate] at h
    exact h⟩

theorem bounds (hu : Poly u) :
    let m := printer a plan ok
    let g := clock a plan ok
    (∀ n, m.time n = (a.uniform.time n+2)*((decoder p w).width+2)) ∧
    Poly m.time ∧ Poly (fun n => m.space n (u n*(8*p.pkBytes))) ∧
    Poly g.time ∧ Poly (fun n => g.space n 0) :=
  ⟨fun _ => rfl, (printer a plan ok).polynomial,
    (printer a plan ok).space_poly (hu.mul (Poly.const _)), (clock a plan ok).polynomial,
    (clock a plan ok).space_poly (Poly.const 0)⟩

end
end Frodo.Security.SeedOnly.UniformGate.Routed.OpcodePrinter
