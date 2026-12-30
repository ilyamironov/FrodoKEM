import LazyCore

/-! Interface between the streaming index and the fixed bit encodings.
The split operation accepts a complete derivation address only. -/
namespace Frodo.Security.Figure5Matching.Resources.Indexed

structure Keys (u : ℕ) (D M S C : Type) where
  user : Fin u → Bits
  digest : D → Bits
  cipher : Fin u → C × S → Bits
  split : Bits → Option (D × M × S)
  user_inj : Function.Injective user
  digest_inj : Function.Injective digest
  cipher_inj : Function.Injective (fun z : Fin u × C × S => cipher z.1 z.2)
  userWidth : ℕ
  digestWidth : ℕ
  cipherWidth : ℕ
  user_len : ∀ i, (user i).length ≤ userWidth
  digest_len : ∀ d, (digest d).length ≤ digestWidth
  cipher_len : ∀ i ct, (cipher i ct).length ≤ cipherWidth
  splitWidth : ℕ
  split_len : ∀ x d m s, split x = some (d,m,s) → x.length ≤ splitWidth

end Frodo.Security.Figure5Matching.Resources.Indexed
