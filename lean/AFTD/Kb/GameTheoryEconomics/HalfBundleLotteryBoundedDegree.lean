import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOfLocalLoad

/-!
# half_bundle_lottery_bounded_degree

Topic: fair_division   Node: 20502d69d95d

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1, Claims 3.1–3.3 and Appendix A, and arXiv:2610.09050, Sections 3–4 and Appendix B. Uses a raised bid against independent samples, now with a random sample count and a price bound per item excluding the requesting agent.

Let each agent have subadditive values and a prescribed distribution on bundles. For each good suppose the sum of its request probabilities is at most one and at most D agents have positive request probability, D≥2. There is a finite lottery drawing the prescribed bundles and allocating pairwise disjoint subsets, with each request attaining half its value with conditional probability at least 1/2+1/(6(D−1)).
-/

set_option maxHeartbeats 1600000
open Finset

theorem half_bundle_lottery_bounded_degree
    {n m D : ℕ} {v p : Fin n → Finset (Fin m) → ℝ} (hD : 2 ≤ D)
    (hv : ∀ i A B, v i (A ∪ B) ≤ v i A + v i B)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hs : ∀ e : Fin m, (∑ i, ∑ S : Finset (Fin m), if e ∈ S then p i S else 0) ≤ 1)
    (hd : ∀ e : Fin m, ∃ T : Finset (Fin n), T.card ≤ D ∧
      ∀ i, i ∉ T → (∑ S : Finset (Fin m), if e ∈ S then p i S else 0) = 0) :
    half_bundle_lottery v p (1/2 + 1/(6*((D:ℝ)-1))) := by
  have hd2 : 2 ≤ (D:ℝ) := by exact_mod_cast hD
  have hd1 : 0 < (D:ℝ)-1 := by linarith
  let r := 1/((D:ℝ)-1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; rw [div_le_iff₀ hd1]; linarith
  have he : 1/2 + 1/(6*((D:ℝ)-1)) =
      (1-r) * (((1:ℕ):ℝ)/(((1:ℕ):ℝ)+1)) + r * ((((1:ℕ):ℝ)+1)/(((1:ℕ):ℝ)+2)) := by
    unfold r
    push_cast
    field_simp
    ring
  rw [he]
  apply half_bundle_lottery_of_local_load hv hp 1 hr hr'
  intro e
  obtain ⟨T,hT,hT'⟩ := hd e
  let a := fun i => ∑ S : Finset (Fin m), if e ∈ S then p i S else 0
  have hpos (i) : 0 ≤ a i :=
    sum_nonneg fun s _ => by split; exact (hp i).1 _; exact le_rfl
  let x := fun i => (1+r)*a i
  let f := fun i => x i / (1+x i)
  have hf (i) : (D:ℝ)^2 * f i ≤ ((D:ℝ)-1)^2 * x i + 1 := by
    have hx : 0 ≤ x i := mul_nonneg (by linarith) (hpos i)
    unfold f
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (((D:ℝ)-1)*x i-1)]
  push_cast
  change (∑ i, f i) ≤ 1
  rw [← sum_subset (subset_univ T) (show ∀ i ∈ univ, i ∉ T → f i = 0 by
    intro i _ hi
    have h : a i = 0 := hT' i hi
    simp [f,x,h])]
  have has : (∑ i ∈ T, a i) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => hpos i)).trans (hs e)
  have hx : (∑ i ∈ T, x i) ≤ 1+r := by
    unfold x
    rw [← mul_sum]
    nlinarith
  have hT'' : (T.card:ℝ) ≤ D := by exact_mod_cast hT
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(D:ℝ)^2 by positivity)
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun i _ => hf i)) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,mul_one]
  have id : ((D:ℝ)-1)^2 * (1+r) + D = (D:ℝ)^2 := by
    unfold r; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg ((D:ℝ)-1))]
