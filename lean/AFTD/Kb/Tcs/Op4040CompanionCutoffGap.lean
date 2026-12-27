import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040CompanionGapPrimal

/-!
# op4040_companion_cutoff_gap

Topic: combinatorics   Node: 08a0d6b8a07f

Provenance: original. Related work: OP-4040, IN-2827. Exact fixed-cutoff comparison asked in the discussion of https://rainwangphy.github.io/aftd-platform/blog/2026-12-18-op-3950/ for the paired distance bound motivated by arXiv:2612.17520. The ordinary program is the polynomial case of arXiv:2612.00830. Experiments 67150, 80917, 80938 and 80947.

For real sequences on the natural numbers write F and Q for the dimension-six spherical zonal series of f through degree 22 and of q through degree 12, respectively. Call f feasible if f(0)=1, f(k)≤0 for 12<k≤22 and F is nonnegative on [−1,1]. First, there exists a feasible f with f(k)≥0 for 1≤k<12 and F(1)>900. Second, for every feasible f, without any low coefficient sign assumption, and every q with 0<q(0)≤1, q(k)≥max(0,(1−(k/12)²)f(k)) for 1≤k≤12 and Q nonnegative throughout [−1,1], one has F(1)<889. The sequences beyond the indicated cutoffs are unrestricted.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace PairedQuadrature
open Finset
noncomputable section

def a : List (ℤ × ℤ) := [(-178,191361), (-177,834421), (-142,2197824), (-141,683256),
  (-111,2131510), (-110,2559306), (-57,6656097), (-43,1721659), (-42,1038802),
  (15,5386739), (16,2140111), (51,1762416), (52,3734987), (106,2946251),
  (107,5335442), (160,1173577), (161,1999598)]

def b : List (ℤ × ℤ) := [(-162,723545), (-113,2266011), (-112,3176947), (-51,12121202),
  (-50,1586212), (16,12619967), (17,3218209), (81,5865815), (82,2930068), (138,1785716)]

def scale : ℕ → ℤ
  | 0 => 1
  | k+1 => ((k:ℤ)+4)*200*scale k

def pair (i : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 4*i)
  | k+1 => let v := pair i k
           (v.2, (2*(k:ℤ)+6)*i*v.2-((k:ℤ)+1)*(k+4)*40000*v.1)

def moment (k : ℕ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | e :: es => e.2 * (pair e.1 k).1 + moment k es

def D : ℤ := -moment 12 a
def A (k : ℕ) : ℤ := scale 12 * moment k a
def B (k : ℕ) : ℤ := scale 12 * moment k b

lemma mass : 0 < D ∧ 0 ≤ B 0 ∧ D + A 0 + B 0 < 889 * D := by decide +kernel

lemma low (k : ℕ) (hk : 1 ≤ k) (kt : k ≤ 12) :
    0 ≤ A k + D*scale k ∧ B k ≤ 0 ∧
    144*(A k + D*scale k)+(144-(k:ℤ)^2)*B k ≤ 0 := by
  interval_cases k <;> decide +kernel

lemma high (k : ℕ) (hk : 13 ≤ k) (kt : k ≤ 22) :
    0 ≤ A k + D*scale k := by
  interval_cases k <;> decide +kernel

lemma scale_pos (k : ℕ) : 0 < (scale k : ℝ) := by
  induction k with
  | zero => norm_num [scale]
  | succ k ih => rw [scale]; push_cast; positivity

lemma scaled (i : ℤ) (k : ℕ) :
    ((pair i k).1 : ℝ) = scale k * spherical_zonal_term 6 k (i/200) ∧
    ((pair i k).2 : ℝ) = scale (k+1) * spherical_zonal_term 6 (k+1) (i/200) := by
  induction k with
  | zero =>
    have z0 : spherical_zonal_term 6 0 (i/200) = 1 :=
      congrFun (spherical_zonal_term_one 6 0 (by decide)).2 _
    have h := (op4040_zonal_lowering 6 (by decide) 0 (i/200)).2
    norm_num [z0] at h
    constructor
    · norm_num [pair,scale,z0]
    · norm_num [pair,scale]
      linarith
  | succ k ih =>
    have h := (op4040_zonal_lowering 6 (by decide) (k+1) (i/200)).2
    norm_num at h
    refine ⟨ih.2, ?_⟩
    simp only [pair, Int.cast_sub, Int.cast_mul, ih.1, ih.2]
    simp only [scale]
    push_cast
    linear_combination -40000 * (k+4) * (scale k : ℝ) * h

lemma quadrature (xs : List (ℤ × ℤ))
    (hx : ∀ e ∈ xs, -200 ≤ e.1 ∧ e.1 ≤ 200 ∧ 0 ≤ e.2)
    (m : ℕ) (f : ℕ → ℝ) (hf : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 6 m f x) :
    0 ≤ ∑ k ∈ range (m+1), f k * ((↑(scale 12 * moment k xs) : ℝ) / scale k) := by
  induction xs with
  | nil => simp [moment]
  | cons e es ih =>
    obtain ⟨l,r,w⟩ := hx e (by simp)
    have l' : (-200:ℝ) ≤ e.1 := by exact_mod_cast l
    have r' : (e.1:ℝ) ≤ 200 := by exact_mod_cast r
    have w' : (0:ℝ) ≤ e.2 := by exact_mod_cast w
    have he := hf (e.1/200) (abs_le.mpr ⟨by linarith,by linarith⟩)
    have h := add_nonneg (mul_nonneg (mul_nonneg (scale_pos 12).le w') he)
      (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)))
    rw [spherical_zonal_series_eq_sum_term, Finset.mul_sum, ← Finset.sum_add_distrib] at h
    refine le_trans h (le_of_eq ?_)
    apply sum_congr rfl
    intro k _
    rw [moment]
    push_cast
    rw [(scaled e.1 k).1]
    field_simp [(scale_pos k).ne']
    <;> ring

def u (k : ℕ) : ℝ := A k / (scale k : ℝ)
def v (k : ℕ) : ℝ := B k / (scale k : ℝ)

lemma from_int (k : ℕ) (h : 0 ≤ A k + D * scale k) : 0 ≤ u k + D := by
  have hh : (0:ℝ) ≤ (A k : ℝ) + D * (scale k : ℝ) := by exact_mod_cast h
  rw [u, div_add' _ _ _ (scale_pos k).ne']
  exact div_nonneg hh (scale_pos k).le

lemma charge (k : ℕ) (hk : 1 ≤ k) (kt : k ≤ 12) (x y : ℝ)
    (hc : max 0 ((1-((k:ℝ)/12)^2)*x) ≤ y) :
    x * (u k + D) + y * v k ≤ 0 := by
  obtain ⟨lo,neg,s⟩ := low k hk kt
  have neg' : v k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg) (scale_pos k).le
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hc
  rcases le_total x 0 with h|h
  · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg h (from_int k lo))
      (mul_nonpos_of_nonneg_of_nonpos h₁ neg')
  have s' : 144*((A k : ℝ) + D*(scale k : ℝ)) + (144-(k:ℝ)^2)*(B k : ℝ) ≤ 0 := by
    exact_mod_cast s
  have cmp : u k + D + (1 - ((k:ℝ)/12)^2)*v k ≤ 0 := by
    unfold u v
    apply nonpos_of_mul_nonpos_right _ (show (0:ℝ) < 144*(scale k : ℝ) from
      mul_pos (by norm_num) (scale_pos k))
    field_simp [(scale_pos k).ne']
    <;> linarith
  linarith only [mul_nonpos_of_nonneg_of_nonpos h cmp, mul_le_mul_of_nonpos_right h₂ neg']

lemma bound (f q : ℕ → ℝ) (hf : f 0 = 1) (ht : ∀ k : ℕ, 12 < k → k ≤ 22 → f k ≤ 0)
    (hF : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 6 22 f x)
    (hq : q 0 ≤ 1)
    (hc : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → max 0 ((1-((k:ℝ)/12)^2)*f k) ≤ q k)
    (hQ : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 6 12 q x) :
    spherical_zonal_series 6 22 f 1 < 889 := by
  have hf' : 0 ≤ ∑ k ∈ range (22+1), f k * u k := quadrature a (by decide +kernel) _ f hF
  have hq' : 0 ≤ ∑ k ∈ range (12+1), q k * v k := quadrature b (by decide +kernel) _ q hQ
  have hi : ∑ j ∈ range 10, f (12+j+1)*(u (12+j+1) + D) ≤ 0 := by
    refine sum_nonpos (fun j hj => ?_)
    have := mem_range.mp hj
    exact mul_nonpos_of_nonpos_of_nonneg (ht _ (by omega) (by omega))
      (from_int _ (high _ (by omega) (by omega)))
  have lo : ∑ j ∈ range 12, (f (j+1)*(u (j+1) + D) + q (j+1)*v (j+1)) ≤ 0 := by
    refine sum_nonpos (fun j hj => ?_)
    have := mem_range.mp hj
    exact charge _ (by omega) (by omega) _ _ (hc _ (by omega) (by omega))
  have hd : (0:ℝ) < D := by exact_mod_cast mass.1
  have h₀ : u 0 = A 0 := by simp [u,scale]
  have h₁ : v 0 = B 0 := by simp [v,scale]
  have hv : q 0 * v 0 ≤ B 0 := by
    rw [h₁]
    exact mul_le_of_le_one_left (by exact_mod_cast mass.2.1) hq
  have hmass : (D:ℝ) + A 0 + (B 0 : ℝ) < 889 * (D : ℝ) := by exact_mod_cast mass.2.2
  have total :
      (∑ k ∈ range (22+1), f k * (u k+D)) + (∑ k ∈ range (12+1), q k * v k) < 889 * (D:ℝ) := by
    rw [sum_range_succ',sum_range_succ' (fun k => q k * v k),hf,h₀]
    rw [show 22 = 12+10 by decide,sum_range_add]
    rw [sum_add_distrib] at lo
    linarith only [hmass,hv,hi,lo]
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [spherical_zonal_series_eq_sum_term]
  simp only [(fun k => (spherical_zonal_term_one 6 k (by decide)).1),mul_one]
  simp only [mul_add,sum_add_distrib,← sum_mul] at total
  linarith only [total,hf',hq']
end
end PairedQuadrature

theorem op4040_companion_cutoff_gap :
    (∃ f : ℕ → ℝ, f 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < 12 → 0 ≤ f k) ∧
      (∀ k : ℕ, 12 < k → k ≤ 22 → f k ≤ 0) ∧
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 6 22 f x) ∧
      900 < spherical_zonal_series 6 22 f 1) ∧
    (∀ f q : ℕ → ℝ, f 0 = 1 →
      (∀ k : ℕ, 12 < k → k ≤ 22 → f k ≤ 0) →
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 6 22 f x) →
      (0 < q 0 ∧ q 0 ≤ 1) →
      (∀ k : ℕ, 1 ≤ k → k ≤ 12 → max 0 ((1-((k:ℝ)/12)^2)*f k) ≤ q k) →
      (∀ x : ℝ, |x| ≤ 1 → 0 ≤ spherical_zonal_series 6 12 q x) →
      spherical_zonal_series 6 22 f 1 < 889) := by
  refine ⟨op4040_companion_gap_primal, ?_⟩
  intro f q hf ht hF hq hc hQ
  exact PairedQuadrature.bound f q hf ht hF hq.2 hc hQ
