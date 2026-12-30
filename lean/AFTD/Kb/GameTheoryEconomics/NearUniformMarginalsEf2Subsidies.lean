import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MarginalSpreadEfcEnvyFreeable

/-!
# near_uniform_marginals_ef2_subsidies

Topic: fair_division   Node: ba5eba0c61c5

Provenance: helper lemma. OP-4563, IN-3118. Uniform specialization of marginal_spread_efc_envy_freeable. Together with near_uniform_marginals_no_ef1_subsidies this supplies the upper bound for the near-uniform case.

Let n be positive and m any natural number. Assume normalized monotone nonnegative valuations on subsets of m goods and real numbers 0<a≤b. If each marginal gain from adding a missing good is between a and b inclusive and (n−1)(b−a)≤a, some complete allocation is EF2 and envy-freeable. Each rival bundle has a single set of at most two goods whose removal suffices simultaneously for all agents.
-/

open Finset in
theorem near_uniform_marginals_ef2_subsidies {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (bounds : ∀ i S g, g ∉ S → v i S + a ≤ v i (insert g S) ∧ v i (insert g S) ≤ v i S + b)
    (ratio : ((n:ℝ)-1)*(b-a) ≤ a) :
    ∃ A : Fin m → Fin n, allocation_is_efc 2 v A ∧ allocation_is_envy_freeable v A ∧
      ∀ j, ∃ R ⊆ allocation_bundle A j, R.card ≤ 2 ∧
        ∀ i, v i (allocation_bundle A j \ R) ≤ v i (allocation_bundle A i) := by
  refine marginal_spread_efc_envy_freeable hn v hv a ha
    (fun i S g hg => (bounds i S g hg).1) (fun _ => b-a) ?_ 1 ?_
  · intro i j S g hg
    linarith only [(bounds i S g hg).2,(bounds j S g hg).1]
  · intro D hd
    rw [sum_const,nsmul_eq_mul,Nat.cast_one,one_mul]
    have h : (D.card:ℝ)+1 ≤ n := by exact_mod_cast (show D.card+1 ≤ n from hd)
    exact (mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ (n:ℝ)-1 by linarith only [h])
      (sub_nonneg.mpr hab)).trans ratio
