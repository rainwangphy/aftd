import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet
import AFTD.Kb.Tcs.IsDifferenceSetMultiplier
import AFTD.Kb.Tcs.DifferenceSetPrimeDvdOrder
import AFTD.Kb.Tcs.DifferenceSetPrimeNeParamPrime
import AFTD.Kb.Tcs.DifferenceSetPrimeNotDvdCardPos
import AFTD.Kb.Tcs.PrimeNotDvdPredOfLt

/-!
# difference_set_disproves_multiplier_conjecture

Topic: combinatorics   Node: 788bd2d59644

Provenance: formalization of a published result. Source: arXiv:2612.07668 Theorem 12

Let D be a (v, k, λ)-difference set with order n = p^(2r-2)K in a finite additive abelian group G with parameters v = p^r(t+1)M, k = p^(r-1)tK, λ = p^(r-1)(t-p^(r-1))K, where p is an odd prime, r ≥ 2, t = ℓ^b = (p^r-1)/(p-1) for a prime ℓ and b ≥ 1, m ≥ 2 with p ∤ m, Q = t^2, K = Q^(m-1), and M = ∑_{i=0}^{m-1} Q^i. If every multiplier s of D satisfies (t + 1 : ℤ) ∣ (s - 1), then ℓ divides n, ℓ does not divide v, and ℓ is not a multiplier of D.
-/

open scoped BigOperators in
/-- Disproof of the Multiplier Conjecture for abelian difference sets (Theorem 12). -/
theorem difference_set_disproves_multiplier_conjecture
    {p r ℓ b m t Q K M v k lambda n : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p)
    (hr : 2 ≤ r)
    (hℓ : Nat.Prime ℓ)
    (hb : 1 ≤ b)
    (ht_pow : t = ℓ ^ b)
    (ht_geom : t * (p - 1) = p ^ r - 1)
    (hm : 2 ≤ m)
    (hpm : ¬ p ∣ m)
    (hQ : Q = t ^ 2)
    (hK : K = Q ^ (m - 1))
    (hM : M = ∑ i ∈ Finset.range m, Q ^ i)
    (hv : v = p ^ r * (t + 1) * M)
    (hk : k = p ^ (r - 1) * t * K)
    (hlambda : lambda = p ^ (r - 1) * (t - p ^ (r - 1)) * K)
    (hn : n = p ^ (2 * r - 2) * K)
    {G : Type*} [AddCommGroup G] [Fintype G]
    (D : Finset G)
    (hD : is_difference_set D v k lambda)
    (h_thm11 : ∀ s : ℤ, is_difference_set_multiplier D s → (t + 1 : ℤ) ∣ (s - 1)) :
    ℓ ∣ n ∧ ¬ (ℓ ∣ v) ∧ ¬ is_difference_set_multiplier D (ℓ : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact difference_set_prime_dvd_order hb ht_pow hm hQ hK hn
  · have hp_ne : p ≠ ℓ :=
      difference_set_prime_ne_param_prime hp hp_odd hr hℓ hb ht_pow ht_geom
    exact difference_set_prime_not_dvd_card_pos hp hℓ hb ht_pow hp_ne (by omega) hQ hM hv
  · intro hmult
    have hdvd : (t + 1 : ℤ) ∣ ((ℓ : ℤ) - 1) := h_thm11 (ℓ : ℤ) hmult
    have h1t : 1 ≤ t := by
      rw [ht_pow]; exact Nat.one_le_pow b ℓ hℓ.pos
    have hℓt : ℓ ≤ t := by
      rw [ht_pow]; exact Nat.le_self_pow (by omega) ℓ
    exact (prime_not_dvd_pred_of_lt hℓ h1t hℓt) hdvd
