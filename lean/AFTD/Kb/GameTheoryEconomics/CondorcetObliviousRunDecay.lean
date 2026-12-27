import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRunLocal

/-!
# condorcet_oblivious_run_decay

Topic: social_choice   Node: 8bc7a5309fa8

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Tests a proposed coupling or association principle for condorcet_oblivious_sampling_ceiling.

On a finite probability space with nonnegative masses d summing to one let u,a,b and sequences p_r,q_r take values in [0,1], and let v,e be nonnegative. Suppose E[e] ≤ δ and v ≤ (a+b+1/10000)u+e pointwise. For each natural r assume E[b(up_r)^4] ≤ 10^(−13) E[(up_r)^4], E[a q_r^4] ≤ E[q_r^4]/4, and E[p_r v q_r^3] = E[q_r^4] = E[(up_(r+1))^4]. Then E[(up_r)^4] ≤ (2/125)^r + 5δ for all natural r.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_run_decay {Ω : Type} [Fintype Ω] (d u v a b e : Ω → ℝ) (p : ℕ → Ω → ℝ)
    (q : ℕ → Ω → ℝ) (δ : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : ∑ i, d i = 1)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hp : ∀ r i, 0 ≤ p r i ∧ p r i ≤ 1)
    (hq : ∀ r i, 0 ≤ q r i ∧ q r i ≤ 1)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (he : ∀ i, 0 ≤ e i) (he' : ∑ i, d i * e i ≤ δ)
    (hdom : ∀ i, v i ≤ (a i+b i+1/10000)*u i+e i)
    (hr : ∀ r, ∑ i, d i * b i * (u i * p r i)^4 ≤
      (1/10000000000000) * ∑ i, d i * (u i * p r i)^4)
    (hc : ∀ r, ∑ i, d i * a i * (q r i)^4 ≤ (1/4)*∑ i, d i * (q r i)^4)
    (hflow : ∀ r, ∑ i, d i * p r i * v i * (q r i)^3 =
      ∑ i, d i * (q r i)^4)
    (hstat : ∀ r, ∑ i, d i * (q r i)^4 = ∑ i, d i * (u i * p (r+1) i)^4) :
    ∀ r, ∑ i, d i * (u i * p r i)^4 ≤ (2/125 : ℝ)^r + 5*δ := by
  have hδ : 0 ≤ δ := le_trans (sum_nonneg fun i _ => mul_nonneg (hd i) (he i)) he'
  intro r
  induction r with
  | zero =>
    have h0 : (∑ i, d i * (u i * p 0 i)^4) ≤ ∑ i, d i := by
      refine sum_le_sum fun i _ => mul_le_of_le_one_right (hd i) ?_
      exact pow_le_one₀ (mul_nonneg (hu i) (hp 0 i).1)
        ((mul_le_of_le_one_right (hu i) (hp 0 i).2).trans (hu' i))
    rw [pow_zero]
    linarith
  | succ r ih =>
    have localBound (i : Ω) :
        4*(d i * p r i * v i * (q r i)^3) ≤
        (1/64+1/10000)*(d i * (u i * p r i)^4) +
        1000000000*(d i * b i * (u i * p r i)^4) +
        12*(d i * a i * (q r i)^4) + (3/1000+3/10000)*(d i * (q r i)^4) +
        4*(d i * e i) := by
      have h := condorcet_oblivious_run_local (u i) (v i) (p r i) (q r i) (a i) (b i) (e i)
        (hu i) (hv i) (hp r i).1 (hp r i).2 (hq r i).1 (hq r i).2 (ha i).1 (hb i).1
        (he i) (hdom i)
      have h1 := mul_le_mul_of_nonneg_right (ha i).2 (show 0 ≤ (u i * p r i)^4 by positivity)
      have h2 := mul_le_mul_of_nonneg_right (hb i).2 (show 0 ≤ (q r i)^4 by positivity)
      linarith only [mul_le_mul_of_nonneg_left h (hd i), mul_le_mul_of_nonneg_left h1 (hd i),
        mul_le_mul_of_nonneg_left h2 (hd i)]
    have h := sum_le_sum (s := univ) fun i _ => localBound i
    simp only [sum_add_distrib, ← mul_sum] at h
    rw [hflow r] at h
    rw [← hstat r, pow_succ]
    have pos : 0 ≤ (2/125 : ℝ)^r := by positivity
    linarith only [h, hr r, hc r, he', ih, hδ, pos]
