import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# abel_sum_prefix_le

Topic: approximation   Node: c690e54ca496

Provenance: helper lemma. step towards wspt_approximation_ratio_lp

Abel summation by parts for prefix-bounded sequences with non-increasing non-negative weights on Fin n: if the prefix sums of p * A are bounded by ρ times the prefix sums of p * B for all k, and weights w / p are non-increasing under σ, then ∑ w * A ≤ ρ * ∑ w * B.
-/

open Finset
open scoped BigOperators Pointwise
private theorem abel_sum_prefix_le_sum_antitone {n : ℕ} (d f : Fin n → ℝ) (hd : Antitone d)
    (hd0 : ∀ i, 0 ≤ d i) (hf : ∀ k : Fin n, (∑ i, if i ≤ k then f i else 0) ≤ 0) :
    ∑ i, d i*f i ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let dn := d (Fin.last n)
    have hlast : ∑ i : Fin (n+1), f i ≤ 0 := by simpa only [if_pos (Fin.le_last _)] using hf (Fin.last n)
    have hsub : (∑ i : Fin n, (d i.castSucc-dn)*f i.castSucc) ≤ 0 := by
      apply ih
      · exact fun a b hab => sub_le_sub_right (hd (Fin.castSucc_le_castSucc_iff.mpr hab)) _
      · intro i
        exact sub_nonneg.mpr (hd (Fin.le_last _))
      · intro k
        simpa [Fin.sum_univ_castSucc, not_le.mpr (Fin.castSucc_lt_last k)] using hf k.castSucc
    have id : (∑ i : Fin (n+1), d i*f i) =
        (∑ i : Fin n, (d i.castSucc-dn)*f i.castSucc) + dn*(∑ i, f i) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := f),mul_add,mul_sum]
      simp_rw [sub_mul, sum_sub_distrib]
      dsimp only [dn]
      ring
    rw [id]
    linarith [mul_nonpos_of_nonneg_of_nonpos (hd0 (Fin.last n)) hlast]

/-- Abel summation by parts for prefix-bounded sequences with non-increasing weights on Fin n. -/
theorem abel_sum_prefix_le {n : ℕ}
    (p w : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hw : ∀ j, 0 < w j)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ a b : Fin n, a ≤ b → w (σ b) * p (σ a) ≤ w (σ a) * p (σ b))
    (A B : Fin n → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hprefix : ∀ k : Fin n,
      (∑ l : Fin n, if l ≤ k then p (σ l) * A (σ l) else 0) ≤
      ρ * (∑ l : Fin n, if l ≤ k then p (σ l) * B (σ l) else 0)) :
    ∑ j : Fin n, w j * A j ≤ ρ * ∑ j : Fin n, w j * B j := by
  let d := fun j => w (σ j)/p (σ j)
  let f := fun j => p (σ j)*A (σ j)-ρ*(p (σ j)*B (σ j))
  have hd : Antitone d := fun a b hab => (div_le_div_iff₀ (hp _) (hp _)).mpr (hσ a b hab)
  have h := abel_sum_prefix_le_sum_antitone d f hd (fun i => div_nonneg (hw _).le (hp _).le) (by
    intro k
    have he (i : Fin n) : (if i ≤ k then f i else 0) =
        (if i ≤ k then p (σ i)*A (σ i) else 0)-ρ*(if i ≤ k then p (σ i)*B (σ i) else 0) := by
      by_cases hi : i ≤ k <;> simp [hi,f]
    simp only [he,sum_sub_distrib,← mul_sum,sub_nonpos]
    exact hprefix k)
  have he (i : Fin n) : d i*f i = w (σ i)*A (σ i)-ρ*(w (σ i)*B (σ i)) := by
    dsimp [d,f]
    field_simp [ne_of_gt (hp _)]
    <;> ring
  simp_rw [he] at h
  rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp σ (fun j => w j*A j), Equiv.sum_comp σ (fun j => w j*B j)] at h
  linarith
