import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergRankJoin
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergCountBlocks
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_rank_limit

Topic: combinatorics   Node: 72901ce93894

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For each fixed r ≥ 2 the quotient (c₀(k−1,r)−1)/k tends to a finite real limit as k tends to infinity, equal to the supremum of these quotients over positive k.
-/

set_option maxHeartbeats 3000000
open Filter Topology

/-- For each fixed r ≥ 2 the quotient (c₀(k−1,r)−1)/k tends to a finite real limit as k tends to infinity, equal to the supremum of these quotients over positive k. -/
theorem alternating_tverberg_rank_limit {r : ℕ} (hr : 2 ≤ r) :
    ∃ L : ℝ, Tendsto (fun k : ℕ =>
      ((alternating_tverberg_number (k-1) r 0 : ℝ) - 1) / k) atTop (𝓝 L) ∧
      ∀ k : ℕ, 1 ≤ k → ((alternating_tverberg_number (k-1) r 0 : ℝ) - 1) / k ≤ L := by
  let u (k : ℕ) : ℝ := if k = 0 then 0 else 1 - (alternating_tverberg_number (k-1) r 0 : ℝ)
  have sub : Subadditive u := by
    intro m n
    by_cases hm : m = 0
    · simp [hm,u]
    by_cases hn : n = 0
    · simp [hn,u]
    have he := alternating_tverberg_rank_join hr (m-1) (n-1) 0 0
    rw [show m-1+(n-1)+1=m+n-1 by omega,Nat.zero_add] at he
    have he' : (alternating_tverberg_number (m-1) r 0 : ℝ) +
        alternating_tverberg_number (n-1) r 0 ≤
        alternating_tverberg_number (m+n-1) r 0 + (1:ℝ) := by exact_mod_cast he
    simp only [u,if_neg hm,if_neg hn,if_neg (show m+n ≠ 0 by omega)]
    linarith
  have upper (k : ℕ) (h : 1 ≤ k) :
      alternating_tverberg_number (k-1) r 0 ≤ ((r+1)*r)*k := by
    let m := r*k+1
    have hc : alternating_tverberg_tolerant (k-1) r 0 (m*r) := by
      by_contra bad
      obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
      have hle := alternating_tverberg_count_blocks hr (le_refl (m*r))
        (fun k i => b i < L i (p k)) Y hY hg
        (fun i => order_type_homogeneous_no_alternation p hp (L i) (b i)) 1 (by
          intro j
          obtain ⟨i,hi⟩ := he (p j)
          exact ⟨{i},by simp,by simpa using hi⟩)
      have := Nat.mul_le_mul_left r (show (k-1+1)/2 ≤ k by omega)
      unfold m at hle
      omega
    have hn : alternating_tverberg_number (k-1) r 0 ≤ m*r :=
      Nat.sInf_le (s := { i | alternating_tverberg_tolerant (k-1) r 0 i }) hc
    refine hn.trans ?_
    rw [show (r+1)*r*k=(r*k+k)*r by ring]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)
  have bdd : BddBelow (Set.range fun k => u k / k) := by
    refine ⟨-(((r:ℝ)+1)*r),?_⟩
    rintro _ ⟨k,rfl⟩
    by_cases hk : k=0
    · simp [hk] <;> positivity
    have hk' : (0:ℝ)<k := by exact_mod_cast (show 0 < k by omega)
    apply (le_div_iff₀ hk').mpr
    have hb : (alternating_tverberg_number (k-1) r 0 : ℝ) ≤ ((r+1:ℝ)*r)*k := by
      exact_mod_cast upper k (by omega)
    simp only [u, if_neg hk]
    linarith
  have he (k : ℕ) (hk : 1 ≤ k) :
      -(u k / (k:ℝ)) = ((alternating_tverberg_number (k-1) r 0 : ℝ)-1)/k := by
    simp [u,show k≠0 by omega,← neg_div]
  refine ⟨-sub.lim, (sub.tendsto_lim bdd).neg.congr' ?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact he k hk
  · intro k hk
    rw [← he k hk]
    exact neg_le_neg (sub.lim_le_div bdd (by omega))
