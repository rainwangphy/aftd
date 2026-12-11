import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# clique_internal_edges_gain_ge

Topic: graphs   Node: 03655ca09177

Provenance: helper lemma. arXiv:2612.14509 Lemma 1

For natural numbers $h \le s \le t$, completing a clique of size $t$ that currently contains $s$ vertices gains at least $(t - s)(t + h - 1)/2$ internal edges, so $(t - s)(t + h - 1) \le 2 (\binom{t}{2} - \binom{s}{2})$.
-/

lemma clique_internal_edges_gain_ge_two_mul_choose_two (n : ℕ) :
    2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  rw [hk]
  omega

/-- Lower bound on the number of internal edges gained when completing a clique of size t from s >= h vertices. -/
lemma clique_internal_edges_gain_ge (s t h : ℕ) (h_hs : h ≤ s) (h_st : s ≤ t) :
    (t - s) * (t + h - 1) ≤ 2 * (t.choose 2 - s.choose 2) := by
  rw [Nat.mul_sub_left_distrib 2, clique_internal_edges_gain_ge_two_mul_choose_two,
    clique_internal_edges_gain_ge_two_mul_choose_two]
  rcases t.eq_zero_or_pos with rfl | ht
  · have : s = 0 := by omega
    have : h = 0 := by omega
    subst this; subst this
    simp
  rcases s.eq_zero_or_pos with rfl | hs
  · have : h = 0 := by omega
    subst this
    simp
  · have h1 : s * (s - 1) ≤ t * (t - 1) := Nat.mul_le_mul h_st (by omega)
    have h2 : 1 ≤ t + h := by omega
    zify [h_st, h1, ht, hs, h2]
    have : (t : ℤ) * (t - 1) - (s : ℤ) * (s - 1) = ((t : ℤ) - s) * (t + s - 1) := by ring
    rw [this]
    nlinarith
