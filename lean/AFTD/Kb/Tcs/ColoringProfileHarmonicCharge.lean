import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Tcs.F

/-!
# coloring_profile_harmonic_charge

Topic: information   Node: 53676ff256b4

Provenance: helper lemma. Disjoint signatures and the independence polynomial toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let a₁,…,aₙ be positive reals with n>0, s>0 and s+aᵢ ≤ 1. Let H be their harmonic mean. Write f(x)=1 when x ≤ 0 and (1−exp(−x))/x otherwise. For each real X, f(X−sum aᵢ) divided by the product of s+aᵢ is at most f(X−nH)/(s+H)^n.
-/

namespace ColoringHarmonic

lemma slope_mono {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) (hb : s+b ≤ 1) :
    a^2/(s+a)-a^2/2 ≤ b^2/(s+b)-b^2/2 := by
  have hb' := ha.trans_le hab
  have h1 : s/(s+a) ≤ 1-a := by
    rw [div_le_iff₀ (by positivity : 0 < s+a)]
    nlinarith
  have h2 : s/(s+b) ≤ 1-b := by
    rw [div_le_iff₀ (by positivity : 0 < s+b)]
    nlinarith
  have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
  have hlo : 0 ≤ 1 - (a+b)/2 - s/(s+a)*(s/(s+b)) := by
    nlinarith only [h3,mul_nonneg ha.le (show 0 ≤ 1-b by linarith),
      mul_nonneg hb'.le (show 0 ≤ 1-a by linarith)]
  apply sub_nonneg.mp
  convert! mul_nonneg (sub_nonneg.mpr hab) hlo using 1
  field_simp
  ring

lemma concave_log {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ConcaveOn ℝ (Set.Ici (1-s)⁻¹) (fun u : ℝ => -Real.log (s+u⁻¹)+u⁻¹/2) := by
  let F (u : ℝ) := -Real.log (s+u⁻¹)+u⁻¹/2
  let D := Set.Ici (1-s)⁻¹
  have hp (u : ℝ) (hu : u ∈ D) : 0 < u := (inv_pos.mpr (sub_pos.mpr hs')).trans_le hu
  have hd (u) (hu : u ∈ D) :
      HasDerivAt F ((u⁻¹)^2/(s+u⁻¹)-(u⁻¹)^2/2) u := by
    have hu' := hp u hu
    have h1 := (hasDerivAt_id' u).inv hu'.ne'
    have h2 := ((h1.const_add s).log (show s + u⁻¹ ≠ 0 by positivity)).neg.add (h1.div_const (2 : ℝ))
    simp only [Pi.inv_apply] at h2
    convert! h2 using 1
    field_simp
    <;> ring
  have hdiff : DifferentiableOn ℝ F D := fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _) hdiff.continuousOn (hdiff.mono interior_subset)
  intro x hx y hy hxy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  rw [(hd y hy').deriv,(hd x hx').deriv]
  have hi := one_div_le_one_div_of_le (inv_pos.mpr (sub_pos.mpr hs')) (show (1-s)⁻¹ ≤ x from hx')
  simp only [one_div,inv_inv] at hi
  exact slope_mono hs (inv_pos.mpr (hp _ hy')) (inv_anti₀ (hp _ hx') hxy) (by linarith)

open Finset in
lemma log_prod {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (s H : ℝ)
    (hs : 0 < s) (ha : ∀ i, 0 < a i) (hmax : ∀ i, s + a i ≤ 1)
    (hH : 0 < H) (hmean : (∑ i, (a i)⁻¹) * H = n) :
    Real.log ((s+H)^n) + ((∑ i, a i) - n*H)/2 ≤ Real.log (∏ i, (s+a i)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs' : s < 1 := by linarith [hmax ⟨0,hn⟩,ha ⟨0,hn⟩]
  have hmem (i) (_ : i ∈ (univ : Finset (Fin n))) : (a i)⁻¹ ∈ Set.Ici (1-s)⁻¹ := by
    change (1-s)⁻¹ ≤ (a i)⁻¹
    exact inv_anti₀ (ha i) (by linarith [hmax i])
  have ht := (concave_log hs hs').le_map_sum
    (w := fun _ : Fin n => (n : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [hn.ne']) hmem
  have hav : (n : ℝ)⁻¹ * (∑ i, (a i)⁻¹) = H⁻¹ := by
    apply (mul_left_cancel₀ hn'.ne')
    rw [← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
    exact (eq_div_iff hH.ne').mpr hmean |>.trans (div_eq_mul_inv _ _)
  simp only [smul_eq_mul,← mul_sum,hav,inv_inv] at ht
  rw [Real.log_pow,Real.log_prod (fun i _ => (add_pos hs (ha i)).ne')]
  have hu := mul_le_mul_of_nonneg_left ht hn'.le
  rw [← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul,sum_add_distrib,sum_neg_distrib,
    ← sum_div] at hu
  linarith only [hu]

end ColoringHarmonic

namespace ColoringHarmonic
noncomputable def phi (x : ℝ) := if x ≤ 0 then (1 : ℝ) else (1-Real.exp (-x))/x

lemma shifted_pos (x : ℝ) (hx : 0 < x) :
    phi x * Real.exp (x/2) = Real.sinh (x/2)/(x/2) := by
  rw [phi,if_neg hx.not_ge,Real.sinh_eq,div_mul_eq_mul_div,sub_mul,
    one_mul,← Real.exp_add,show -x+x/2 = -(x/2) by ring]
  ring

lemma shifted_mono : Monotone (fun x => phi x * Real.exp (x/2)) := by
  have hconv : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici _) Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn ?_
    intro x hx y hy hxy
    have hx' : 0 ≤ x := interior_subset hx
    have hy' : 0 ≤ y := interior_subset hy
    rw [Real.deriv_sinh,Real.cosh_le_cosh,abs_of_nonneg hx',abs_of_nonneg hy']
    exact hxy
  intro x y hxy
  change phi x * Real.exp (x/2) ≤ phi y * Real.exp (y/2)
  by_cases hx : x ≤ 0
  · have he : phi x = 1 := if_pos hx
    rw [he,one_mul]
    by_cases hy : y ≤ 0
    · rw [show phi y = 1 from if_pos hy,one_mul,Real.exp_le_exp]
      linarith
    rw [shifted_pos _ (by linarith)]
    refine le_trans (Real.exp_le_one_iff.mpr (by linarith)) ?_
    rw [le_div_iff₀ (by linarith : 0 < y/2),one_mul]
    exact Real.self_le_sinh_iff.mpr (by linarith)
  have hx' : 0 < x/2 := by linarith
  have hy' : 0 < y/2 := by linarith
  rw [shifted_pos _ (by linarith),shifted_pos _ (by linarith)]
  simpa only [Real.sinh_zero,sub_zero] using
    hconv.secant_mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx'.le)
      (Set.mem_Ici.mpr hy'.le) hx'.ne' hy'.ne' (by linarith)

end ColoringHarmonic

open Finset in
theorem coloring_profile_harmonic_charge
    {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (s X H : ℝ)
    (hs : 0 < s) (ha : ∀ i, 0 < a i) (hmax : ∀ i, s + a i ≤ 1)
    (hH : 0 < H) (hmean : (∑ i, (a i)⁻¹) * H = n) :
    let f (x : ℝ) := if x ≤ 0 then (1 : ℝ) else (1-Real.exp (-x))/x
    f (X - ∑ i, a i) / (∏ i, (s + a i)) ≤
      f (X - n*H) / (s+H)^n := by
  intro f
  have hsl : (n : ℝ)*H ≤ ∑ i, a i := by
    have hh (i) (_ : i ∈ (univ : Finset (Fin n))) :
        2*H ≤ a i + (a i)⁻¹ * H^2 := by
      have := ha i
      field_simp
      nlinarith [sq_nonneg (a i - H)]
    have hl := sum_le_sum hh
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← sum_mul,
      sq,← mul_assoc _ H H,hmean] at hl
    linarith only [hl]
  have hphi : f (X-∑ i, a i) * Real.exp ((X-∑ i, a i)/2) ≤
      f (X-n*H) * Real.exp ((X-n*H)/2) :=
    ColoringHarmonic.shifted_mono (sub_le_sub_left hsl X)
  have h1 := ColoringHarmonic.log_prod hn a s H hs ha hmax hH hmean
  have hp : 0 < ∏ i, (s+a i) := prod_pos fun i _ => add_pos hs (ha i)
  have hF : 0 ≤ f (X-n*H) := by
    unfold f
    split
    · norm_num
    next hu =>
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by linarith)
  have h2 : (s+H)^n * Real.exp ((X-n*H)/2) ≤
      (∏ i, (s+a i)) * Real.exp ((X-∑ i, a i)/2) := by
    have h := Real.exp_le_exp.mpr (show Real.log ((s+H)^n)+(X-n*H)/2 ≤
        Real.log (∏ i, (s+a i))+(X-∑ i, a i)/2 by linarith only [h1])
    rwa [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),Real.exp_log hp] at h
  rw [div_le_div_iff₀ hp (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((X-∑ i, a i)/2))
  linarith only [mul_le_mul_of_nonneg_right hphi (show 0 ≤ (s+H)^n by positivity),
    mul_le_mul_of_nonneg_left h2 hF]
