import AFTD.Prelude
import AFTD.Kb.Tcs.CliqueInternalEdgesGainGe

/-!
# clique_internal_edges_loss_le

Topic: graphs   Node: b6d0ada96dbc

Provenance: helper lemma. arXiv:2612.14509 Lemma 1

For natural numbers $s \le h$, discarding $s$ vertices from a clique loses at most $s(h - 1)/2$ internal edges, so $2 \binom{s}{2} \le s(h - 1)$.
-/

/-- Upper bound on the number of internal edges lost when discarding a clique containing s <= h vertices. -/
lemma clique_internal_edges_loss_le (s h : ℕ) (h_sh : s ≤ h) :
    2 * s.choose 2 ≤ s * (h - 1) := by
  rw [clique_internal_edges_gain_ge_two_mul_choose_two]
  exact Nat.mul_le_mul_left s (Nat.sub_le_sub_right h_sh 1)
