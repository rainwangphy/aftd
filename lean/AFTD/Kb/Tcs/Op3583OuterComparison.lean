import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# op3583_outer_comparison

Topic: combinatorics   Node: 8b4d248ce5d4

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

For a positive differentiable function G on [1,∞) with 0 ≤ tG′(t) ≤ pG(t), the symmetrized ratio at the two arguments (r+1/r)/2 and (s+1/s)/2 is strictly smaller than that of r^p and s^p whenever the positive radii differ and p > 0.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_outer_comparison (p : ℕ) (hp : 0 < p) (G Q : ℝ → ℝ)
    (hG : ∀ t ≥ 1, 0 < G t ∧ 0 ≤ Q t ∧ t * Q t ≤ p * G t ∧ HasDerivAt G (Q t) t)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    let X := (r+r⁻¹)/2
    let Y := (s+s⁻¹)/2
    (G X - G Y)^2/(G X * G Y) < (r^p - s^p)^2/(r*s)^p := by
  let T := fun a : ℝ => (a+a⁻¹)/2
  have ht (a : ℝ) (ha : 0 < a) : 1 ≤ T a := by
    unfold T
    field_simp
    nlinarith [sq_nonneg (a-1)]
  have mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
      G (T a)*a^p < G (T b)*b^p ∧ G (T b)*a^p < G (T a)*b^p := by
    have cmp (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
        G x ≤ G y ∧ G y * x^p ≤ G x * y^p := by
      have dx (z : ℝ) (hz : 1 ≤ z) := (hG z hz).2.2.2
      have dr (z : ℝ) (hz : 1 ≤ z) := (dx z hz).fun_div (hasDerivAt_pow p z)
        (pow_ne_zero p (show z ≠ 0 by linarith))
      constructor
      · apply monotoneOn_of_deriv_nonneg (convex_Ici (1:ℝ)) (f := G)
          (fun z hz => (dx z hz).continuousAt.continuousWithinAt)
          (fun z hz => (dx z (interior_subset hz)).differentiableAt.differentiableWithinAt)
          _ hx hy hxy
        intro z hz
        rw [(dx z (interior_subset hz)).deriv]
        exact (hG z (interior_subset hz)).2.1
      · have decr : AntitoneOn (fun z => G z / z^p) (Set.Ici 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ici (1:ℝ))
            (fun z hz => (dr z hz).continuousAt.continuousWithinAt)
            (fun z hz => (dr z (interior_subset hz)).differentiableAt.differentiableWithinAt)
          intro z hz
          have hz' : 1 ≤ z := interior_subset hz
          have hzp : 0 < z := by linarith
          rw [(dr z hz').deriv]
          apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
          have he : z ^ p = z ^ (p-1) * z := by
            conv_lhs => rw [← Nat.sub_add_cancel hp,pow_succ]
          rw [he]
          linarith [mul_le_mul_of_nonneg_right (hG z hz').2.2.1 (pow_nonneg hzp.le (p-1))]
        exact (div_le_div_iff₀ (pow_pos (show 0 < y by linarith) p)
          (pow_pos (show 0 < x by linarith) p)).mp (decr hx hy hxy)
    have hta := ht a ha
    have htb := ht b hb
    have hpa : 0 < T a := by linarith
    have hpb : 0 < T b := by linarith
    have ab := pow_lt_pow_left₀ hab ha.le hp.ne'
    rcases le_total (T a) (T b) with h|h
    · obtain ⟨h1,h2⟩ := cmp _ _ hta htb h
      refine ⟨mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 ab (by positivity) (hG _ htb).1,?_⟩
      have hh : (T b)^p*a^p < (T a)^p*b^p := by
        rw [← mul_pow,← mul_pow]
        apply pow_lt_pow_left₀ _ (by positivity) hp.ne'
        unfold T
        field_simp
        nlinarith
      apply lt_of_mul_lt_mul_right _ (pow_pos hpa p).le
      linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg ha.le p),
        mul_lt_mul_of_pos_left hh (hG _ hta).1]
    · obtain ⟨h1,h2⟩ := cmp _ _ htb hta h
      refine ⟨?_,mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 ab (by positivity) (hG _ hta).1⟩
      have hh : (T a)^p*a^p < (T b)^p*b^p := by
        rw [← mul_pow,← mul_pow]
        apply pow_lt_pow_left₀ _ (by positivity) hp.ne'
        unfold T
        field_simp
        nlinarith
      apply lt_of_mul_lt_mul_right _ (pow_pos hpb p).le
      linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg ha.le p),
        mul_lt_mul_of_pos_left hh (hG _ htb).1]
  intro X Y
  have hx := (hG _ (ht r hr)).1
  have hy := (hG _ (ht s hs)).1
  change 0 < G X at hx
  change 0 < G Y at hy
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_pow]
  have h : 0 < (G X*r^p - G Y*s^p)*(G Y*r^p - G X*s^p) := by
    rcases lt_or_gt_of_ne hrs with h|h
    · obtain ⟨h1,h2⟩ := mono r s hr hs h
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
    · obtain ⟨h1,h2⟩ := mono s r hs hr h
      exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  linarith only [h]
