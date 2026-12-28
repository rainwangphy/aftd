import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# half_bundle_duration_independent_ranks_bound

Topic: fair_division   Node: 85653c1db373

Provenance: helper lemma. OP-4146. Obstruction to a duration-independent extension of the scheduling method of half_bundle_lottery_two_grant_costs. Experiments 85559 and 85582.

Five jobs are sorted by duration. Suppose a random choice of deadline ranks makes the probability of rank at most t at least ct/5 for every job and t from one through five. Require every outcome of positive mass to pass the following necessary workload test for every nondecreasing vector of positive integer durations. The jobs with duration times one plus their rank at most six must have combined duration strictly below six. Then c is at most 5/6. Thus one common law of deadline ranks for all sorted durations cannot certify 6/7. This does not preclude adapting the law to the durations.
-/

open Finset
set_option maxHeartbeats 1800000

theorem half_bundle_duration_independent_ranks_bound {Ω : Type} [Fintype Ω] (q : Ω → ℝ)
    (r : Ω → Fin 5 → ℕ) (c : ℝ) (hq : q ∈ Lottery ℝ Ω)
    (mass : ∀ i : Fin 5, ∀ t : ℕ, 1 ≤ t → t ≤ 5 →
      c * t ≤ 5 * ∑ ω, if r ω i ≤ t then q ω else 0)
    (fit : ∀ ω, 0 < q ω → ∀ k : Fin 5 → ℕ, Monotone k → (∀ i, 0 < k i) →
      (∑ i, if (r ω i+1)*k i ≤ 6 then k i else 0) < 6) :
    c ≤ 5/6 := by
  classical
  let bit (ω : Ω) (i : Fin 5) (t : ℕ) : ℕ := if r ω i ≤ t then 1 else 0
  let pay (ω : Ω) := bit ω 0 5 + bit ω 1 5 + bit ω 2 5 + bit ω 3 5 +
    bit ω 3 1 + bit ω 4 1 + bit ω 4 2
  have cap (ω : Ω) (h : 0 < q ω) : pay ω ≤ 4 := by
    have a := fit ω h ![1,1,1,3,3] (by decide) (by decide)
    have b := fit ω h ![1,1,1,1,3] (by decide) (by decide)
    have d := fit ω h ![1,1,1,2,2] (by decide) (by decide)
    have e := fit ω h ![1,1,1,1,2] (by decide) (by decide)
    simp only [Fin.sum_univ_succ,Finset.sum_empty,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Finset.univ_eq_empty,add_zero,mul_one] at a b d e
    have iOne (i : Fin 5) : (if r ω i + 1 ≤ 6 then 1 else 0) = bit ω i 5 := by
      unfold bit
      split_ifs <;> omega
    have iTwo (i : Fin 5) : (if (r ω i + 1)*2 ≤ 6 then 2 else 0) = 2*bit ω i 2 := by
      unfold bit
      split_ifs <;> omega
    have iThree (i : Fin 5) : (if (r ω i + 1)*3 ≤ 6 then 3 else 0) = 3*bit ω i 1 := by
      unfold bit
      split_ifs <;> omega
    have aa : bit ω 0 5 + (bit ω 1 5 + (bit ω 2 5 +
        (3*bit ω 3 1 + 3*bit ω 4 1))) < 6 := by
      rw [← iOne,← iOne,← iOne,← iThree,← iThree]
      exact a
    have bb : bit ω 0 5 + (bit ω 1 5 + (bit ω 2 5 +
        (bit ω 3 5 + 3*bit ω 4 1))) < 6 := by
      rw [← iOne,← iOne,← iOne,← iOne,← iThree]
      exact b
    have dd : bit ω 0 5 + (bit ω 1 5 + (bit ω 2 5 +
        (2*bit ω 3 2 + 2*bit ω 4 2))) < 6 := by
      rw [← iOne,← iOne,← iOne,← iTwo,← iTwo]
      exact d
    have ee : bit ω 0 5 + (bit ω 1 5 + (bit ω 2 5 +
        (bit ω 3 5 + 2*bit ω 4 2))) < 6 := by
      rw [← iOne,← iOne,← iOne,← iOne,← iTwo]
      exact e
    clear a b d e
    have hi (i : Fin 5) (j : ℕ) : bit ω i j ≤ 1 := by unfold bit; split <;> decide
    have hi3 : bit ω 3 1 ≤ bit ω 3 2 := by unfold bit; split_ifs <;> omega
    have h0 := hi 0 5
    have h1 := hi 1 5
    have h2 := hi 2 5
    have h3 := hi 3 5
    have h4 := hi 4 2
    unfold pay
    omega
  let award (i : Fin 5) (t : ℕ) (ω : Ω) : ℝ := if r ω i ≤ t then q ω else 0
  have pw (ω : Ω) :
      award 0 5 ω + award 1 5 ω + award 2 5 ω + award 3 5 ω +
      award 3 1 ω + award 4 1 ω + award 4 2 ω ≤ 4 * q ω := by
    rcases (hq.1 ω).eq_or_lt with hz|hp
    · simp [award,←hz]
    have h := mul_le_mul_of_nonneg_right
      (show (pay ω : ℝ) ≤ 4 by exact_mod_cast cap ω hp) hp.le
    simpa only [pay,bit,award,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      add_mul,ite_mul,one_mul,zero_mul] using h
  have b := sum_le_sum (s:=univ) fun ω _ => pw ω
  simp only [sum_add_distrib,← mul_sum,hq.2,mul_one] at b
  have a (i : Fin 5) : c * 5 ≤ 5 * ∑ ω, award i 5 ω := by
    simpa [award] using mass i 5 (by decide) (by decide)
  have d (i : Fin 5) : c ≤ 5 * ∑ ω, award i 1 ω := by
    simpa [award] using mass i 1 (by decide) (by decide)
  have e : c * 2 ≤ 5 * ∑ ω, award 4 2 ω := by
    simpa [award] using mass 4 2 (by decide) (by decide)
  linarith only [b,a 0,a 1,a 2,a 3,d 3,d 4,e]
