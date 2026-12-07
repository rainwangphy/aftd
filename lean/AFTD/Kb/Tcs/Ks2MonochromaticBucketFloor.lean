import AFTD.Prelude

/-!
# ks2_monochromatic_bucket_floor

Topic: np_completeness   Node: 74f956a2268d

Provenance: helper lemma. arXiv:2611.27740, Section 3, Lemmas 3.3–3.5. Hypergraph rounding, sparse column identities and flat orthogonal blocks in the repeated-frame soundness proof.

For r at least two, an r-element edge, auxiliary number t of absolute value at most two, and vertex averages all in the middle interval of radius 2/(r-1), all above it, or all below it, the local column energy before scaling is at least r-4r/(r-1)^2.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
theorem ks2_positive_bucket_bound {V : Type*} (S : Finset V) (r : ℕ) (hr : 2 ≤ r) (hc : S.card = r)
    (y : V → ℝ) (t : ℝ) (ht : -2 ≤ t) (hy : ∀ v ∈ S, 2/((r:ℝ)-1) ≤ y v) :
    (r:ℝ) - (r:ℝ)*(2/((r:ℝ)-1))^2 ≤
      ((∑ v ∈ S, y v)+t)^2 + (r:ℝ) - ∑ v ∈ S, (y v)^2 := by
  let k := 2/((r:ℝ)-1)
  let b := fun v => y v-k
  let B := ∑ v ∈ S,b v
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hk : 0 ≤ k := div_nonneg (by norm_num) (by linarith)
  have hbk : (r:ℝ)*k = k+2 := by dsimp [k]; field_simp [show (r:ℝ)-1 ≠ 0 by linarith]; ring
  have hb (v) (hv : v ∈ S) : 0 ≤ b v := sub_nonneg.mpr (hy v hv)
  have hB : 0 ≤ B := sum_nonneg hb
  have hsum : (∑ v ∈ S,y v) = (r:ℝ)*k+B := by
    simp [B,b,sum_sub_distrib,hc,nsmul_eq_mul]
  have he : (∑ v ∈ S,(y v)^2) = (r:ℝ)*k^2 + (2*k)*B + ∑ v ∈ S,(b v)^2 := by
    calc
      _ = ∑ v ∈ S, (k^2+(2*k)*b v+(b v)^2) := sum_congr rfl fun _ _ => by dsimp [b]; ring
      _ = _ := by simp [sum_add_distrib, ← mul_sum, hc, nsmul_eq_mul,B]
  have hsq : (∑ v ∈ S, (b v)^2) ≤ B^2 := sum_sq_le_sq_sum_of_nonneg hb
  have hmono : (k+B)^2 ≤ ((∑ v ∈ S, y v)+t)^2 := by
    apply pow_le_pow_left₀ (add_nonneg hk hB) _ 2
    rw [hsum,hbk]; linarith
  change (r:ℝ) - (r:ℝ)*k^2 ≤ _
  rw [he]
  nlinarith [sq_nonneg k]

theorem ks2_monochromatic_bucket_floor {V : Type*} (S : Finset V) (r : ℕ) (hr : 2 ≤ r)
    (hc : S.card = r) (y : V → ℝ) (t : ℝ) (ht : |t| ≤ 2)
    (hy : (∀ v ∈ S, |y v| ≤ 2/((r:ℝ)-1)) ∨
      (∀ v ∈ S, 2/((r:ℝ)-1) ≤ y v) ∨ (∀ v ∈ S, y v ≤ -(2/((r:ℝ)-1)))) :
    (r:ℝ) - 4*(r:ℝ)/((r:ℝ)-1)^2 ≤
      ((∑ v ∈ S,y v)+t)^2 + (r:ℝ) - ∑ v ∈ S,(y v)^2 := by
  have he : 4*(r:ℝ)/((r:ℝ)-1)^2 = (r:ℝ)*(2/((r:ℝ)-1))^2 := by rw [div_pow]; ring
  rw [he]
  rcases hy with h|h|h
  · have hs : (∑ v ∈ S,(y v)^2) ≤ (r:ℝ)*(2/((r:ℝ)-1))^2 := calc
      _ ≤ ∑ _v ∈ S, (2/((r:ℝ)-1))^2 := sum_le_sum fun v hv => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h v hv) 2
      _ = _ := by simp [hc, nsmul_eq_mul]
    nlinarith [sq_nonneg ((∑ v ∈ S,y v)+t)]
  · exact ks2_positive_bucket_bound S r hr hc y t (abs_le.mp ht).1 h
  · have hh := ks2_positive_bucket_bound S r hr hc (fun v => -y v) (-t)
      (by linarith [(abs_le.mp ht).2]) (fun v hv => by linarith [h v hv])
    simp only [neg_sq] at hh
    rw [show (∑ v ∈ S, -y v)+ -t = -((∑ v ∈ S, y v)+t) by rw [sum_neg_distrib]; ring] at hh
    simpa only [neg_sq] using hh
