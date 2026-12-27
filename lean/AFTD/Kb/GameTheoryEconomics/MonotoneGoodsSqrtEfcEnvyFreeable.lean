import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MonotoneConsensusExpBound
import AFTD.Kb.GameTheoryEconomics.PathEfcEnvyFreeableUpper
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsConnectedAllocation

/-!
# monotone_goods_sqrt_efc_envy_freeable

Topic: fair_division   Node: 2255d7928422

Provenance: original. Related work: OP-4563. Compare arXiv:2509.09252 Theorem 3 for consensus halving, arXiv:2608.04340 Corollary 2 for prime-power populations and arXiv:2610.14994 Section 5 for the subsidy question. Use monotone_consensus_exp_bound and PersonalTop.reassign.

For n at least two agents with monotone nonnegative real valuations on the subsets of m goods, every natural deletion budget c satisfying c squared times n at least 18 times m times the natural logarithm of n admits a complete allocation that is both envy-free up to c goods and envy-freeable by nonnegative subsidies.
-/

set_option maxHeartbeats 1800000
namespace MenuBound

lemma numeric {n m c : ℕ} (hn : 2 ≤ n) (hm : n*c < m)
    (hc : 18 * (m:ℝ) * Real.log n ≤ (c:ℝ)^2 * n) :
    ∃ t : ℝ, 0 < t ∧ (n:ℝ)^3 * ((n:ℝ) - 2 + 2 * Real.cosh t)^m <
      (n:ℝ)^m * Real.exp (((c:ℝ)+1) * t) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith only [hn2]
  have hmR : (n:ℝ) * c < m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hmR
  have hl : 0 < Real.log n := Real.log_pos (by linarith only [hn2])
  have hc0 : (0:ℝ) < c := by
    by_contra! h
    have e : (c:ℝ) = 0 := le_antisymm h (by positivity)
    have hpos : 0 < (18:ℝ) * m * Real.log n := by positivity
    rw [e] at hc
    linarith only [hc, hpos]
  let x := (c:ℝ) * n / (2 * m)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : 0 < 1 + x := by positivity
  have he : 2 * (m:ℝ) * x = (c:ℝ) * n := by
    unfold x
    field_simp <;> ring
  let y := x^2 / ((1 + x) * (n:ℝ))
  have hy : 0 < y := by unfold y; positivity
  have hy1 : 0 < 1 + y := by positivity
  have cost : (m:ℝ) * y = (c:ℝ) * x / (2 * (1 + x)) := by
    unfold y
    have he' := congrArg (fun z : ℝ => z * x) he
    field_simp <;> linarith only [he, he']
  have budget : 3 * Real.log n ≤ (c:ℝ) * x / (2 * (1 + x)) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 3 * Real.log n * 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h : x < 1 / 2 := by
          unfold x
          rw [div_lt_iff₀ (by positivity)]
          linarith only [hmR]
        linarith only [h]
      _ ≤ (c:ℝ) * x := by
        apply (mul_le_mul_iff_right₀ (show 0 < 2 * (m:ℝ) by positivity)).mp
        have he' := congrArg (fun z : ℝ => (c:ℝ) * z) he
        linarith only [hc, he']
  have lower : x / (1 + x) ≤ Real.log (1 + x) := by
    calc
      _ = 1 - (1 + x)⁻¹ := by field_simp <;> ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hx1
  have upper : Real.log (1 + y) ≤ y := by
    linarith only [Real.log_le_sub_one_of_pos hy1]
  have ht : 0 < Real.log (1 + x) := Real.log_pos (by linarith only [hx])
  refine ⟨Real.log (1 + x), ht, ?_⟩
  have base : (n:ℝ) - 2 + 2 * Real.cosh (Real.log (1 + x)) = (n:ℝ) * (1 + y) := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hx1]
    unfold y
    field_simp <;> ring
  rw [base]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (pow_pos hn0 3).ne' (pow_pos (mul_pos hn0 hy1) m).ne', Real.log_pow, Real.log_pow,
    Real.log_mul hn0.ne' hy1.ne', Real.log_mul (pow_pos hn0 m).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp]
  have gain : (c:ℝ) * (x / (1 + x)) = 2 * ((c:ℝ) * x / (2 * (1 + x))) := by field_simp <;> ring
  push_cast
  linarith only [ht, budget, cost, gain, mul_le_mul_of_nonneg_left lower hc0.le,
    mul_le_mul_of_nonneg_left upper hm0.le]


end MenuBound

open Finset

theorem monotone_goods_sqrt_efc_envy_freeable {n m c : ℕ} (hn : 2 ≤ n)
    (hc : 18 * (m:ℝ) * Real.log n ≤ (c:ℝ)^2 * n)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ A : Fin m → Fin n, allocation_is_efc c v A ∧ allocation_is_envy_freeable v A := by
  by_cases small : m ≤ n*c
  · obtain ⟨A,_,fair,paid⟩ := path_efc_envy_freeable_upper small v hv
    exact ⟨A,fair,paid⟩
  obtain ⟨t,ht,budget⟩ := MenuBound.numeric hn (lt_of_not_ge small) hc
  obtain ⟨B,cons⟩ := monotone_consensus_exp_bound (c:=c) hn v hv t ht
    (by rw [show (n:ℝ)*n^2 = n^3 by ring]; exact budget)
  obtain ⟨π,p,nn,paid⟩ := PersonalTop.reassign B v
  let A := π.symm ∘ B
  have fiber (i) : allocation_bundle A i = allocation_bundle B (π i) := by
    ext; simp [allocation_bundle,A,Equiv.symm_apply_eq]
  refine ⟨A,?_,p,nn,?_⟩
  · intro i j
    rw [fiber,fiber]
    exact cons i _ _
  intro i j
  rw [fiber,fiber]
  exact paid i j
