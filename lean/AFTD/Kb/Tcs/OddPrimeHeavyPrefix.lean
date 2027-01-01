import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeLogWeightBound

/-!
# odd_prime_heavy_prefix

Topic: graphs   Node: 28ce2e2a5f85

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For every integer H ≥ 2 and real ε > 0 there exists a natural K such that whenever K² < 2n, the sum of w(t) = t^(log(2)/log(2n) − 1) over odd primes t ≤ K with t² < 2n and w(t) ≤ ε/H exceeds H.
-/

theorem odd_prime_heavy_prefix (H : ℕ) (hH : 2 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, K*K < 2*n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      let w := fun r : ℕ => (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1)
      (H:ℝ) < ∑ t ∈ S.filter (fun t => t ≤ K ∧ w t ≤ ε / (H:ℝ)), w t := by
  classical
  obtain ⟨b,hb⟩ := exists_nat_gt (2*(H:ℝ) / ε)
  let B := max 3 b
  have tail : ∃ F : Finset ℕ, (∀ r ∈ F, r.Prime ∧ B ≤ r) ∧
      (H:ℝ) < ∑ r ∈ F, 1/(r:ℝ) := by
    by_contra! bad
    apply not_summable_one_div_on_primes
    refine summable_of_sum_le (c := (H:ℝ) + ∑ r ∈ Finset.range B, 1/(r:ℝ)) ?_ ?_
    · intro r
      exact Set.indicator_nonneg (fun p _ => by positivity) r
    intro U
    let P := U.filter Nat.Prime
    have eq : (∑ r ∈ U, Set.indicator {p : ℕ | p.Prime} (fun t : ℕ => 1/(t:ℝ)) r) =
        ∑ r ∈ P, 1/(r:ℝ) := by
      unfold P
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r.Prime <;> simp [Set.indicator,hr]
    rw [eq,← Finset.sum_filter_add_sum_filter_not P (fun r => B ≤ r)]
    apply add_le_add
    · apply bad
      intro r hr
      obtain ⟨hp,hge⟩ := Finset.mem_filter.mp hr
      exact ⟨(Finset.mem_filter.mp hp).2,hge⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hr => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hr).2))
      (fun _ _ _ => by positivity)
  obtain ⟨F,hF,hbig⟩ := tail
  let K := F.sup id
  refine ⟨K,?_⟩
  intro n hn S w
  have hHp : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlog : 0 ≤ Real.log 2 / Real.log (2*(n:ℝ)) := by
    apply div_nonneg (Real.log_nonneg (by norm_num))
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  have sub : F ⊆ S.filter (fun t => t ≤ K ∧ w t ≤ ε / (H:ℝ)) := by
    intro r hr
    obtain ⟨pr,hB⟩ := hF r hr
    have ho : 2 < r := (show 3 ≤ r from (le_max_left _ _).trans hB)
    have hK : r ≤ K := Finset.le_sup (f := id) hr
    have hs := (Nat.mul_le_mul hK hK).trans_lt hn
    have hmem : r ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Nat.le_mul_of_pos_right _ pr.pos).trans_lt hs),pr,ho,hs⟩
    refine Finset.mem_filter.mpr ⟨hmem,hK,(odd_prime_log_weight_bound ho.le hs).2.trans ?_⟩
    have hp : (0:ℝ) < r := by exact_mod_cast pr.pos
    apply (div_le_div_iff₀ hp hHp).mpr
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).mp
    exact hb.le.trans (by exact_mod_cast (show b ≤ r from (le_max_right _ _).trans hB))
  refine hbig.trans_le (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f:=w)
    sub (fun r _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  apply Finset.sum_le_sum
  intro r hr
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast (hF r hr).1.one_lt.le
  unfold w
  rw [Real.rpow_sub_one (zero_lt_one.trans_le h1).ne']
  exact div_le_div_of_nonneg_right (Real.one_le_rpow h1 hlog) (Nat.cast_nonneg _)
