import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergWeakSite
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_affine_chart_site

Topic: combinatorics   Node: 8ec814bc81fb

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Integer projected height construction from 91742 and 91746. See state/campaigns/op_4489_tolerance_additivity/projected-orders.md.

A list of oriented homogeneous coordinates with a positive height chart gives an alternating insertion witness whenever zero-sum tests pass a nondecreasing assignment and all but the last color at the initial point.
-/

set_option maxHeartbeats 3000000

private theorem aftd_chart_homogeneous {d m : ℕ}
    (X : Fin (m+1) → Fin (d+1) → ℝ)
    (hdet : ∀ f : Fin (d+1) → Fin (m+1), StrictMono f →
      0 < Matrix.det (fun i j => X (f j) i))
    (c : Fin d → ℝ) (s : Fin (m+1) → ℝ) (hs : ∀ j, 0 < s j)
    (he : ∀ j, s j = X j 0 + ∑ i : Fin d, c i * X j i.succ) :
    is_order_type_homogeneous d (m+1) (fun j i => X j i.succ / s j) := by
  left
  intro f
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => X (f j) i
  let a : Fin (d+1) → ℝ := Matrix.vecCons 1 c
  let B := M.updateRow 0 (∑ k, a k • M k)
  have hB : B.det = M.det := (M.det_updateRow_sum 0 a).trans (by simp [a])
  have h0 (j : Fin (d+1)) : B 0 j = s (f j) := by
    have h : B 0 j = ∑ k, a k * M k j := by
      simp [B, Matrix.updateRow, Function.update, Finset.sum_apply]
    rw [h, Fin.sum_univ_succ, he]
    simp [a, M]
  have hmat :
      (fun i j => Matrix.vecCons (1 : ℝ) (fun l : Fin d => X (f j) l.succ / s (f j)) i) =
      Matrix.of (fun i j => (s (f j))⁻¹ * B i j) := by
    ext i j
    cases i using Fin.cases with
    | zero => simp [h0, (hs (f j)).ne']
    | succ i =>
      simp [B, Matrix.updateRow, Function.update, M, div_eq_mul_inv, mul_comm]
  rw [hmat, Matrix.det_mul_row (fun j => (s (f j))⁻¹) B, hB]
  exact mul_pos (Finset.prod_pos fun j _ => inv_pos.mpr (hs (f j))) (hdet f f.strictMono)

/-- A list of oriented homogeneous coordinates with a positive height chart gives an alternating insertion witness whenever zero-sum tests pass a nondecreasing assignment and all but the last color at the initial point. -/
theorem alternating_tverberg_affine_chart_site {r d m n : ℕ}
    (hr : 2 ≤ r) (hm : d ≤ m)
    (X : Fin (m+1) → Fin (d+1) → ℝ)
    (hdet : ∀ f : Fin (d+1) → Fin (m+1), StrictMono f →
      0 < Matrix.det (fun i j => X (f j) i))
    (c : Fin d → ℝ)
    (hc : ∀ j, 0 < X j 0 + ∑ a : Fin d, c a * X j a.succ)
    (F : Fin r → Fin (d+1) → ℝ) (hz : ∀ a, ∑ i, F i a = 0)
    (u : Fin n → Fin (m+1)) (hu : Monotone u)
    (hg : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → 0 < ∑ a, F i a * X (u k) a)
    (hs : ∀ i : Fin r, i.val+1 < r → 0 < ∑ a, F i a * X 0 a) :
    alternating_tverberg_insertion_witness d r n := by
  classical
  let s (j : Fin (m+1)) := X j 0 + ∑ a : Fin d, c a * X j a.succ
  let p (j : Fin (m+1)) (a : Fin d) := X j a.succ / s j
  have hp : is_order_type_homogeneous d (m+1) p :=
    aftd_chart_homogeneous X hdet c s hc (fun _ => rfl)
  let L (i : Fin r) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin d, (F i a.succ - F i 0 * c a) • ContinuousLinearMap.proj a
  have val (i : Fin r) (x : Fin d → ℝ) :
      L i x = ∑ a : Fin d, (F i a.succ - F i 0 * c a) * x a := by simp [L]
  have good (j : Fin (m+1)) (i : Fin r) (h : 0 < ∑ a, F i a * X j a) :
      -F i 0 < L i (p j) := by
    rw [val]
    simp only [p, ← mul_div_assoc, ← Finset.sum_div]
    apply (lt_div_iff₀ (show 0 < s j from hc j)).mpr
    rw [Fin.sum_univ_succ] at h
    simp only [s, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linarith only [h]
  let bad : Fin r := ⟨r-1, by omega⟩
  refine alternating_tverberg_weak_site (Nat.succ_le_succ hm) p hp u hu L
    (fun i => -F i 0) ?_ (fun k i hi => good (u k) i (hg k i hi)) 0 bad ?_
  · intro x
    by_contra! h
    haveI : Nonempty (Fin r) := ⟨bad⟩
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    have hsum : ∑ i, L i x = 0 := by
      simp_rw [val]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, hz]
      simp
    rw [Finset.sum_neg_distrib, hz, neg_zero, hsum] at hlt
    exact lt_irrefl _ hlt
  · intro i hi
    have hi' : i.val ≠ r-1 := fun h => hi (Fin.ext h)
    exact good 0 i (hs i (by omega))
