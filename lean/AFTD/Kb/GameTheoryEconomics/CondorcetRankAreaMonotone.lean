import AFTD.Prelude

/-!
# condorcet_rank_area_monotone

Topic: social_choice   Node: 3c0017cfe98b

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For a monotone natural valued area B with increments bounded by Q times the interval length and increasing under right translation, increasing each of e,s,d to E,S,D when e ≤ d can only increase Qe+B(s) minus B(s+e−d), in cross-added form with truncated natural arguments.
-/

theorem condorcet_rank_area_monotone
    (B : ℕ → ℕ) (Q : ℕ) (hm : Monotone B)
    (hl : ∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i))
    (hc : ∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t))
    {e E s S d D : ℕ} (he : e ≤ E) (hs : s ≤ S) (hd : d ≤ D) (hed : e ≤ d) :
    Q * e + B s + B (S + E - D) ≤ Q * E + B S + B (s + e - d) := by
  have hsub : s + e - d ≤ s := by omega
  have h1 := hc _ _ (S-s) hsub
  rw [show s+(S-s) = S by omega] at h1
  have h2 : B (S+e-D) ≤ B (s+e-d+(S-s)) := hm (by omega)
  have h3 := hl (S+e-D) (S+E-D) (by omega)
  have h4 := Nat.mul_le_mul_left Q (show (S+E-D)-(S+e-D) ≤ E-e by omega)
  rw [Nat.mul_sub Q E e] at h4
  have h5 := Nat.mul_le_mul_left Q he
  omega
