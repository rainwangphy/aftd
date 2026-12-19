import AFTD.Prelude
import AFTD.Kb.Tcs.ExternalBisectionThreeLadders
import AFTD.Kb.Tcs.BooleanEdgeCost
import AFTD.Kb.Tcs.IsExternalBisection
import AFTD.Kb.Tcs.ExternalProfileGraph
import AFTD.Kb.Physics.BipartiteFrustration
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.IsBridgelessGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# not_cubic_external_bisection_frustration_logarithmic_profile

Topic: graphs   Node: bba09a6a5b78

Provenance: original. Related work: OP-4039, proposed here following the qualitative existence theorem of arXiv:2612.24444, Theorem 1.12. The three-ladder construction refutes the proposed quantitative bound while admitting external bisections.

The following assertion is false. There exist positive real constants c,C and a natural threshold N₀ such that for all natural N,r with N₀ ≤ N, 12 ≤ N, 3 ≤ r and 2r ≤ N the following two bounds hold together. For every natural n ≤ N and every simple graph G on Fin n with decidable adjacency satisfying external_profile_graph G r, some external bisection of G has at most C r log(2N/r) monochromatic edges. Also, there are a natural n ≤ N, a simple graph G on Fin n and a decidable adjacency relation for G satisfying external_profile_graph G r such that every external bisection of G has at least c r log(2N/r) monochromatic edges. The logarithm is natural. Eligibility means connected, bridgeless, cubic, not isomorphic to the exceptional order-ten graph, and having bipartite frustration at most r. An external bisection is a Boolean labeling with equal class sizes and at most one neighbor of the same label at each vertex.
-/

theorem not_cubic_external_bisection_frustration_logarithmic_profile :
    ¬ (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N r : ℕ, N₀ ≤ N → 12 ≤ N → 3 ≤ r → 2 * r ≤ N →
      (∀ n : ℕ, n ≤ N → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        external_profile_graph G r →
        ∃ f, is_external_bisection G f ∧
          (boolean_edge_cost G f : ℝ) ≤ C * r * Real.log (2 * (N : ℝ) / r)) ∧
      (∃ n : ℕ, n ≤ N ∧ ∃ (G : SimpleGraph (Fin n)) (D : DecidableRel G.Adj),
        @external_profile_graph n G D r ∧ ∀ f, is_external_bisection G f →
          c * r * Real.log (2 * (N : ℝ) / r) ≤ (@boolean_edge_cost _ _ _ G D f : ℝ))) := by
  rintro ⟨_,C,_,hc,N₀,h⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (18*C)
  let k := j + N₀ + 1
  have kn : N₀ < k := by unfold k; omega
  have one : 1 ≤ k := by omega
  have kr : 1 ≤ (k : ℝ) := by exact_mod_cast one
  have big : 18*C < (k : ℝ) := hj.trans (by exact_mod_cast (show j < k by unfold k; omega))
  let N := 12*k^2+16
  have nk : k ≤ k^2 := by nlinarith
  have n0 : N₀ ≤ N := by unfold N; omega
  obtain ⟨G,D,ok,_,_,lower⟩ := external_bisection_three_ladders (k^2)
  letI := D
  obtain ⟨f,hf,upper⟩ := (h N 3 n0 (by unfold N; omega) le_rfl (by unfold N; omega)).1 N le_rfl G ok
  have lb : 2*(k:ℝ)^2+1 ≤ (boolean_edge_cost G f : ℝ) := by exact_mod_cast lower f hf
  have pos : (0:ℝ) < k := by linarith
  have logb : Real.log (2*(N:ℝ)/3) ≤ 12*(k:ℝ) := by
    have hN : (N:ℝ) = 12*(k:ℝ)^2+16 := by unfold N; push_cast; rfl
    calc
      _ ≤ Real.log ((6*(k:ℝ))^2) := by
        apply Real.log_le_log (by rw [hN]; positivity)
        rw [hN]
        nlinarith
      _ ≤ _ := by
        rw [Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 6*k by positivity)]
  norm_num only [Nat.cast_ofNat] at upper
  have h1 := (lb.trans upper).trans (mul_le_mul_of_nonneg_left logb (show 0 ≤ C*3 by positivity))
  nlinarith [mul_lt_mul_of_pos_right big pos]
