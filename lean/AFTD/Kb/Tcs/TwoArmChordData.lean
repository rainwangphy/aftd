import AFTD.Prelude

/-!
# TwoArmChordData

Topic: graphs   Node: 9bf9facb9de2

Provenance: helper lemma. step towards oriented_diameter_hamiltonian_subcubic_le

Data witnessing that a chord st of M splits the cycle on Fin n into two arms: indices a,b >= 1 with a <= b and a+b+2 = n, a base vertex s whose chord s(s+a+1) maximises the cyclic distance among all chords of M.
-/

/-- A longest chord st of M, splitting the n-cycle into two arms of internal lengths a ≤ b with a+b+2 = n. -/
structure TwoArmChordData (n : ℕ) [NeZero n] (M : Fin n → Fin n → Prop) where
  a : ℕ
  b : ℕ
  ha : 1 ≤ a
  hab : a ≤ b
  hsum : a + b + 2 = n
  s : Fin n
  hst : M s (s + Fin.ofNat n (a + 1))
  hmax : ∀ u v : Fin n, M u v → min (v - u).val (u - v).val ≤ a + 1
