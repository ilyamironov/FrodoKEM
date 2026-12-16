import SecurityProofs.Figure5.MatchingCCA

/-! The matching-ciphertext bound for the actual Figure 5 field layout.
The three transform hashes are modeled by independent random oracles. -/
namespace Frodo.Security.Figure5Matching
open Games OracleSpec OracleComp Figure5Profile
open Figure5CrossReject (publicG₂ decapsCost)
open Figure5EarlierFinal (publicF bound)
open USimulation (Within)
open Frodo.KEM (Profile)
open scoped Classical
noncomputable section

attribute [local instance] bytesSampler

/-- The final address identifies both the complete ciphertext and its suffix. -/
theorem profile_binding (p : Profile) :
    ∀ a v c z, encode (wire p) a v = encode (wire p) c z → a = c ∧ v = z := by
  rintro ⟨a,s⟩ v ⟨c,t⟩ z h
  have e := Figure5Wire.finish_address_inj p (a₁ := (a,s,v)) (a₂ := (c,t,z)) h
  exact ⟨congrArg (fun x => (x.1,x.2.1)) e, congrArg (fun x => x.2.2) e⟩

/-- For each profile, only the decapsulation budget enters the extra
rejection term. Its salt and prekey lengths are taken from the profile. -/
theorem profile (p : Profile) (pr : Frodo.Ietf.Primitives) (u cap qG qF qD : ℕ)
    (A : Attacker p u)
    (hg : ∀ pp, Within publicG₂ (A pp) qG) (hf : ∀ pp, Within publicF (A pp) qF)
    (hd : ∀ pp, Within decapsCost (A pp) qD)
    (ok : probFailure (runROM (indCCA (saltedFO (pke p pr) (wire p)) u cap A)) = 0) :
    indAdvantage (runROM (indCCA (saltedFO (pke p pr) (wire p)) u cap A)) ok ≤
      bound (u*cap) (qG+qD) (qF+qD) (2^(8*p.secBytes)) (2^(8*p.saltBytes)) (2^(8*p.secBytes)) +
        residual (pke p pr) (wire p) u cap A +
        (qD : ℝ) * (1 + ((u*cap).choose 2 : ℝ) / 2^(8*p.saltBytes)) / 2^(8*p.secBytes) := by
  have salts : Fintype.card (Salt p) = 2^(8*p.saltBytes) := by
    rw [← Fintype.card_congr (SeededEncryption.bytesEquiv p.saltBytes), Fintype.card_fun, Fintype.card_fin]
    simp only [Fintype.card_fin, pow_mul]
    rfl
  simpa only [charge, keyspace, salts, Nat.cast_pow, Nat.cast_ofNat] using
    cca (pke p pr) (wire p) rfl (profile_binding p) (fun e => Figure5G2Collision.profile_pair_eq p e)
      (Figure5PriorInputs.profile_binds p) u cap qG qF qD A hg hf hd ok

set_option maxRecDepth 8192 in
/-- Standard Frodo-640, either matrix generator, with 2^96 challenge slots.
The displayed loss covers early overlaps and rejections with unread prekeys.
The residual event still requires its own bound. -/
theorem profile640 (p : Profile) (level : p.level = .l640) (variant : p.variant = .standard)
    (u cap q : ℕ) (hu : u = 2^32) (hc : cap = 2^64) (hq : q = 2^64)
    (pr : Frodo.Ietf.Primitives) (A : Attacker p u)
    (hg : ∀ pp, Within publicG₂ (A pp) q) (hf : ∀ pp, Within publicF (A pp) q)
    (hd : ∀ pp, Within decapsCost (A pp) q)
    (ok : probFailure (runROM (indCCA (saltedFO (pke p pr) (wire p)) u cap A)) = 0) :
    indAdvantage (runROM (indCCA (saltedFO (pke p pr) (wire p)) u cap A)) ok <
      residual (pke p pr) (wire p) u cap A + (1/2^64 + 1/2^129 + 1/2^191) := by
  have h := profile p pr u cap q q q A hg hf hd ok
  apply h.trans_lt
  have sec : 8*p.secBytes = 128 := by simp [Profile.secBytes, Profile.b, level]
  have salt : 8*p.saltBytes = 256 := by simp [Profile.saltBytes, Profile.secBytes, Profile.b, level, variant]
  generalize residual (pke p pr) (wire p) u cap A = x
  rw [hu, hc, hq, sec, salt, ← pow_add, add_comm (bound ..), add_assoc, add_comm (bound ..)]
  apply add_lt_add_right
  apply add_lt_add
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using MatchingSalt.frodo640
  · unfold bound
    rw [Nat.choose_two_right]
    norm_num

end
end Frodo.Security.Figure5Matching
