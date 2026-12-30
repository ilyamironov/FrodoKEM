import IndexStream
import IndexCacheMeter

/-! Aggregate the controller's charges and the dictionary counters on
one execution. Each continuation is chosen by the same draw, challenge
answer or cache value used to produce the final bit. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed
open Games OracleComp Figure5ResidualCPA
open scoped Classical
noncomputable section
set_option maxRecDepth 5800
set_option maxHeartbeats 840000
open private Figure5ResidualCPA.sample Figure5ResidualCPA.ask from SecurityProofs.Figure5.ResidualCPA
variable {O M C : Type} {u : ℕ}

structure Report (p : Plan O u M C) (t : Trie O) where
  log : Counted p.tree t
  work : ℕ
  growth : ℕ
  calls : ℕ
  fits : ∀ {n r v e}, p.Fits n r v e → work ≤ r ∧ growth ≤ v ∧ calls ≤ e

def measure [Fintype O] [Nonempty O] :
    (p : Plan O u M C) → (t : Trie O) → Result u M C (Report p t)
  | .done v, t => pure ⟨⟨v,0,0,0,1,0,.done v t⟩,0,0,0,
      fun _ => ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩⟩
  | .bill a b c p, t =>
      (fun z => ⟨z.log,a+z.work,b+z.growth,c+z.calls,by
        intro n r v e h
        obtain ⟨ha,hb,hc,hp⟩ := h
        have := z.fits hp
        exact ⟨by omega,by omega,by omega⟩⟩) <$> measure p t
  | @Plan.draw _ _ _ _ X _ _ k, t =>
      Figure5ResidualCPA.sample (Games.uniform X) >>= fun x =>
        (fun z => ⟨⟨z.log.value,z.log.steps+1,z.log.bits,z.log.fresh,z.log.work+1,
          z.log.allocations,.draw (k := fun y => (k y).tree) x z.log.path⟩,
          z.work,z.growth,z.calls,fun h => z.fits (h.2 x)⟩) <$> measure (k x) t
  | .challenge i m n k, t =>
      Figure5ResidualCPA.ask i m n >>= fun c =>
        (fun z => ⟨⟨z.log.value,z.log.steps+1,z.log.bits,z.log.fresh,z.log.work+1,
          z.log.allocations,.challenge (k := fun y => (k y).tree) i m n c z.log.path⟩,
          z.work,z.growth,z.calls,fun h => z.fits (h.2 c)⟩) <$> measure (k c) t
  | .read x k, t =>
    match e : (t.fetch x).1 with
    | some y =>
      (fun z => ⟨⟨z.log.value,z.log.steps+1,z.log.bits+x.length,z.log.fresh,
        z.log.work+1+(t.fetch x).2,z.log.allocations,
        .hit (k := fun a => (k a).tree) x y e z.log.path⟩,z.work,z.growth,z.calls,
        fun h => z.fits (h.2 y)⟩) <$> measure (k y) t
    | none => Figure5ResidualCPA.sample (Games.uniform O) >>= fun y =>
      (fun z => ⟨⟨z.log.value,z.log.steps+1,z.log.bits+x.length,z.log.fresh+1,
        z.log.work+1+(t.fetch x).2+(t.insert x y).2,z.log.allocations+(x.length+1),
        .miss (k := fun a => (k a).tree) x y e z.log.path⟩,z.work,z.growth,z.calls,
        fun h => z.fits (h.2 y)⟩) <$> measure (k y) (t.insert x y).1

theorem erase_measure [Fintype O] [Nonempty O] (p : Plan O u M C) (t : Trie O) :
    (fun z => z.log.value) <$> measure p t = run p.tree t := by
  induction p generalizing t with
  | done => simp [measure,Plan.tree,run]
  | bill _ _ _ _ ih =>
    simp only [measure,Plan.tree,Functor.map_map,ih]
  | draw X k ih | challenge _ _ _ k ih =>
    simp only [measure,Plan.tree,run,map_bind,Functor.map_map,ih]
  | read x k ih =>
    simp only [measure,Plan.tree,run]
    split <;> simp_all only [map_bind,Functor.map_map]

end
end Frodo.Security.Figure5Matching.Resources.Indexed
