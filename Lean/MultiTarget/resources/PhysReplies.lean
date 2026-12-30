import PhysReplyPlan
import PhysCompile
import PhysSize

/-! Compile the publicly determined challenge transcript. The compiler
consumes the public challenge bodies, salts and returned keys in issuance
order. No key generator or hidden setup index occurs in the stream. -/
namespace Frodo.Security.SeedOnly.UniformGate.Physical
open Frodo Figure5Profile Figure5QuantumCPA Figure5Expansion QuantumPuncture
open Figure5MeasuredMulti Figure5MixtureSecurity Rewind Simulation UniformCircuit
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
set_option maxRecDepth 8000
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 7000
set_option pp.maxSteps 500
attribute [local instance] Figure5QuantumCPA.bodyFinite Figure5Profile.finitePub
variable {p : Profile} {u c w a k : ℕ}
open Source PrivateCoins Assembly
open Wire Games SparseDB QuantumSparseStorage.SlotGates
variable [LinearOrder (Derive p)] [NeZero u] [NeZero c]

def response (z : PublicData p u c) (j : GHS5.Slot u c) : Source.Cipher p × Field p :=
  ((z.body j,z.salt j),z.pads.2 j)

def publicStream (w g : ℕ) (src : List (Opcode p)) (z : PublicData p u c) :=
  (replies (response z) src (start p w u) Hist.empty).map (assemble p g)

theorem stream_bound (w g : ℕ) (src : List (Opcode p)) (z : PublicData p u c)
    (stream : List (Token p)) (ok : publicStream w g src z = some stream) :
    stream.length ≤ tokenBound p w (addressWidth p) (g+g) 0 src.length := by
  unfold publicStream at ok
  rw [Option.map_eq_some_iff] at ok
  obtain ⟨⟨ys,i⟩,h,rfl⟩ := ok
  have hlen := replies_length _ _ _ _ _ _ h
  refine (tokens_le p (addressWidth p) (g+g) 0 ys i).trans ?_
  unfold tokenBound
  exact Nat.mul_le_mul_left _ (by omega)

theorem reply_refines (code : (Fin u → Pub p) → List (Opcode p))
    (g : ℕ) (base : Ietf.Primitives)
    (fit : ∀ T pk, Parallel.Fits ((Source.strategy p w u T code).play pk) g g g)
    (words : PublicData p u c → List (Token p))
    (hs : ∀ pk, Simple (code pk))
    (ok : ∀ z, publicStream w g (code z.keys) z = some (words z)) :
    Refines (fun z => parse (wires p w g) (words z)) base
      (fun T => Source.strategy p w u T code) g g g fit := by
  intro v s aux body m
  let pubs := fun i => (v (i,0)).1
  let T := (v (0,0)).2.1
  let dg := (v (0,0)).2.2.1
  let z : PublicData p u c := ⟨pubs,fun i => (v (i,0)).2.2.2,s,aux.2.2,body,m⟩
  have dec := ok z
  unfold publicStream at dec
  rw [Option.map_eq_some_iff] at dec
  obtain ⟨⟨ys,i⟩,valid,emit⟩ := dec
  dsimp only
  rewrite [←emit]
  exact reply_columns (canonical p) 0 T i ys dg Hist.empty _ _ _ _ _ (hs pubs)
    (start p w u) _ _ _ s aux body _ m valid

variable {users caps work : ℕ → ℕ} {X : Type}

theorem reply_corresponds_of_words (f : Family p users work)
    (b : Schedule p users caps (fun n => wires p (work n) (f.uniform.time n)))
    (base : X → Ietf.Primitives) (n : ℕ) [NeZero (users n)] [NeZero (caps n)]
    (hs : ∀ pk, Simple (f.code n pk))
    (emit : ∀ z, publicStream (work n) (f.uniform.time n) (f.code n z.keys) z = some (b.words n z)) :
    Corresponds f b base n :=
  fun x => reply_refines (f.code n) (f.uniform.time n) (base x) (f.fit n) (b.words n) hs emit
end
end Frodo.Security.SeedOnly.UniformGate.Physical
