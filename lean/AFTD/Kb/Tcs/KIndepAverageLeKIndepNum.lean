import AFTD.Prelude
import AFTD.Kb.Tcs.IsKIndep
import AFTD.Kb.Tcs.KIndepNum
import AFTD.Kb.Tcs.CardLeKIndepNum

/-!
# k_indep_average_le_k_indep_num

Topic: graphs   Node: a941eda1e251

Provenance: helper lemma. arXiv:2612.41282, Section 2

For any family of m k-independent finite vertex subsets S_c in a finite graph with m ≥ 1, the average size m⁻¹ ∑_{c=0}^{m-1} |S_c| is at most the k-independence number α_k(G).
-/

/-- The average size of m k-independent finite subsets is at most the k-independence number. -/
theorem k_indep_average_le_k_indep_num {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (m : ℕ) (hm : 1 ≤ m)
    (S : Fin m → Finset V) (hS : ∀ c, is_k_indep G k (S c : Set V)) :
    (m : ℝ)⁻¹ * (∑ c : Fin m, ((S c).card : ℝ)) ≤ (k_indep_num G k : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [inv_mul_le_iff₀ hm_pos]
  calc
    (∑ c : Fin m, ((S c).card : ℝ)) ≤ ∑ c : Fin m, (k_indep_num G k : ℝ) :=
      Finset.sum_le_sum (fun c _ => Nat.cast_le.mpr (card_le_k_indep_num G k (S c) (hS c)))
    _ = m * (k_indep_num G k : ℝ) := by simp
