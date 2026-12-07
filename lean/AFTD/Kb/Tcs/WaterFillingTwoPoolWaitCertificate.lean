import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingReservedStartBound
import AFTD.Kb.Tcs.ParallelPoolAverageWaitBound

/-!
# water_filling_two_pool_wait_certificate

Topic: approximation   Node: 7f92f82ca7d1

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

The total waiting penalty in the two pools when a set of marked jobs all goes to the reserved machines. The two cross terms account for marked and unmarked jobs entering the reserved pool, respectively.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_two_pool_wait_certificate_pool_strip {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (M : Fin n → Fin m) (P : Finset (Fin n)) (R : Finset (Fin m))
    (k : Fin n) :
    (∑ i ∈ R, ∑ j ∈ P with j < k ∧ M j = i, p j) =
      ∑ j ∈ P with j < k ∧ M j ∈ R, p j := by
  simp only [sum_filter, sum_comm (s := R) (t := P)]
  apply sum_congr rfl
  intro j hj
  by_cases he : j < k <;> simp [he, eq_comm]
private theorem water_filling_two_pool_wait_certificate_pool_mean_start {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (M : Fin n → Fin m) (P : Finset (Fin n)) (R : Finset (Fin m))
    (k : Fin n) (s : ℝ)
    (hmin : ∀ i ∈ R, s ≤ ∑ j ∈ P with j < k ∧ M j = i, p j) :
    (R.card:ℝ)*s ≤ ∑ j ∈ P with j < k, p j := by
  have hs := sum_le_sum (f := fun _ => s) (s := R) hmin
  rw [water_filling_two_pool_wait_certificate_pool_strip p hp M P R k] at hs
  simpa using hs.trans (sum_le_sum_of_subset_of_nonneg
      (show P.filter (fun j => j < k ∧ M j ∈ R) ⊆ P.filter (fun j => j < k) by
        intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩)
         (fun j _ _ => hp j))

theorem water_filling_two_pool_wait_certificate {n m : ℕ}
    (p s : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (M : Fin n → Fin m) (S P G : Finset (Fin n))
    (hPS : P ⊆ S) (hGP : G ⊆ P) (R : Finset (Fin m))
    (hR : G.card < R.card) (hH : R.card < m)
    (hpmin : ∀ k ∈ P, s k = ∑ j ∈ P with j < k ∧ M j = M k, p j)
    (hRmin : ∀ k ∈ P, ∀ i ∈ R, s k ≤ ∑ j ∈ P with j < k ∧ M j = i, p j)
    (hHmin : ∀ k ∈ S \ P, ∀ i ∈ Rᶜ, s k ≤ ∑ j ∈ S \ P with j < k ∧ M j = i, p j) :
    let W := ∑ j ∈ P \ G, p j
    let B := ∑ j ∈ G, p j
    let T := ∑ j ∈ S, p j
    2*(∑ j ∈ S, p j*s j) ≤
      (T-B)^2/((m:ℝ)-R.card) + 2*B*W/((R.card:ℝ)-G.card) + 2*T*W/R.card := by
  classical
  let W := ∑ j ∈ P \ G, p j
  let B := ∑ j ∈ G, p j
  let T := ∑ j ∈ S, p j
  let r : ℝ := R.card
  let k : ℝ := G.card
  have hr : 0 < r-k := sub_pos.mpr (by dsimp [r,k]; exact_mod_cast hR)
  have hr' : 0 < r := by dsimp [r]; exact_mod_cast (by omega : 0 < R.card)
  have hh : 0 < (m:ℝ)-r := sub_pos.mpr (by dsimp [r]; exact_mod_cast hH)
  have hcc : (Rᶜ.card : ℝ) = (m:ℝ)-r := by
    rw [card_compl,Fintype.card_fin,Nat.cast_sub hH.le]
  have havg (j : Fin n) (hj : j ∈ S \ P) : ((m:ℝ)-r)*s j ≤ ∑ u ∈ S \ P with u < j, p u := by
    rw [← hcc]
    exact water_filling_two_pool_wait_certificate_pool_mean_start p hp M _ _ j _ (hHmin j hj)
  have hother := parallel_pool_average_wait_bound (S \ P) p s hp _ hh havg
  have hHi : (∑ j ∈ S \ P, p j) ≤ T-B := by
    have hdis := sum_sdiff (hGP.trans hPS) (f := p)
    have hsub : S \ P ⊆ S \ G := sdiff_subset_sdiff_right S hGP
    have := sum_le_sum_of_subset_of_nonneg (f := p) hsub (fun j _ _ => hp j)
    dsimp only [T,B]
    linarith
  have hother' : 2*(∑ j ∈ S \ P, p j*s j) ≤ (T-B)^2/((m:ℝ)-r) := by
    refine le_trans hother (div_le_div_of_nonneg_right ?_ hh.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr hHi) (show 0 ≤ (T-B)+(∑ j ∈ S \ P, p j) by
      have := sum_nonneg (s := S \ P) (fun j _ => hp j); linarith)]
  have hgood (j) (hj : j ∈ G) : s j ≤ W/(r-k) := by
    rw [hpmin j (hGP hj)]
    exact water_filling_reserved_start_bound p hp M P G R hR j
      (by simpa only [← hpmin j (hGP hj)] using hRmin j (hGP hj))
  have hbad (j) (hj : j ∈ P \ G) : s j ≤ T/r := by
    rw [le_div_iff₀ hr',mul_comm]
    have hh := water_filling_two_pool_wait_certificate_pool_mean_start p hp M P R j _ (hRmin j (mem_sdiff.mp hj).1)
    exact hh.trans (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hPS) (fun a _ _ => hp a))
  have hgb := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hgood j hj) (hp j))
  have hbb := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hbad j hj) (hp j))
  rw [← sum_mul] at hgb hbb
  change (∑ j ∈ G,p j*s j) ≤ B*(W/(r-k)) at hgb
  change (∑ j ∈ P \ G,p j*s j) ≤ W*(T/r) at hbb
  have htot := sum_sdiff hPS (f := fun j => p j*s j)
  have hpart := sum_sdiff hGP (f := fun j => p j*s j)
  change _ ≤ (T-B)^2/((m:ℝ)-r)+2*B*W/(r-k)+2*T*W/r
  simp only [div_eq_mul_inv] at hother' hgb hbb ⊢
  linarith only [hother',hgb,hbb,htot,hpart]
