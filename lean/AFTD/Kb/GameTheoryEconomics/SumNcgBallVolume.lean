import AFTD.Prelude

/-!
# sum_ncg_ball_volume

Topic: equilibria   Node: 8ae227417f03

Provenance: helper lemma. arXiv:2612.27395 Section 2, equation (2), helper for Proposition 2.2

In a graph of maximum degree at most d ≥ 40, for L ≥ 2 every open ball of radius L has at most (1+2/d)d^(L−1) vertices.
-/

theorem sum_ncg_ball_volume {n d L : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hd : 40 ≤ d) (hL : 2 ≤ L)
    (hdeg : G.maxDegree ≤ d) :
    ∀ z, ((G.ball z (L : ENat)).ncard : ℝ) ≤ (1 + 2 / (d : ℝ)) * (d : ℝ) ^ (L - 1) := by
  classical
  let B (r : ℕ) (z : Fin n) := (G.ball z (r : ENat)).toFinset
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have expand (r : ℕ) (z : Fin n) :
      B (r+1) z ⊆ insert z ((G.neighborFinset z).biUnion (B r)) := by
    intro x hx
    have he : G.edist z x < ((r+1 : ℕ) : ENat) := by
      rw [SimpleGraph.edist_comm]
      exact SimpleGraph.mem_ball.mp (Set.mem_toFinset.mp hx)
    obtain ⟨p,hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt he)
    rw [← hp] at he
    have hp' : p.length < r+1 := by exact_mod_cast he
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | cons e q =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨_, (G.mem_neighborFinset _ _).mpr e, Set.mem_toFinset.mpr ?_⟩
      rw [SimpleGraph.mem_ball, SimpleGraph.edist_comm]
      have hq : q.length < r := Nat.lt_of_succ_lt_succ hp'
      exact q.edist_le.trans_lt (by exact_mod_cast hq)
  have estimate (r : ℕ) (z : Fin n) :
      ((d : ℝ) - 1) * (B r z).card ≤ (d : ℝ)^r - 1 := by
    induction r generalizing z with
    | zero => simp [B]
    | succ r ih =>
      have hcard : (B (r+1) z).card ≤ (∑ v ∈ G.neighborFinset z, (B r v).card) + 1 :=
        (Finset.card_le_card (expand r z)).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
      have hc := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hcard)
        (show 0 ≤ (d : ℝ) - 1 by linarith)
      push_cast at hc
      rw [mul_add, Finset.mul_sum] at hc
      have hsum := Finset.sum_le_sum (s := G.neighborFinset z) (fun v _ => ih v)
      rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree] at hsum
      have hdeg' : (G.degree z : ℝ) ≤ d := by exact_mod_cast (G.degree_le_maxDegree z).trans hdeg
      have hpow : 0 ≤ (d : ℝ)^r - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
      rw [pow_succ]
      linarith only [hc, hsum, mul_le_mul_of_nonneg_right hdeg' hpow]
  intro z
  rw [Set.ncard_eq_toFinset_card']
  have hd0 : 0 < (d : ℝ) := by linarith
  have hcoef : (d : ℝ) ≤ (d - 1 : ℝ) * (1 + 2 / (d : ℝ)) := by
    field_simp
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < (d : ℝ) - 1 by linarith)
  rw [← mul_assoc]
  have hh := estimate L z
  rw [show (d : ℝ)^L = (d : ℝ) * (d : ℝ)^(L-1) by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at hh
  exact (hh.trans (sub_le_self _ zero_le_one)).trans
    (mul_le_mul_of_nonneg_right hcoef (by positivity))
