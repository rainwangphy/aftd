import AFTD.Prelude
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.CradleCarrierRowChoice

/-!
# cradle_local_phase_tracking

Topic: classical_mechanics   Node: 1f754e61c6e0

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. At the center approximate the slope magnitude by a prefix sum within four. Use the mean value theorem on the phase error and the uniform modulus for the derivative of every prefix.

Let aⱼ lie in [1/4,1] for j<i, Pₕ(x)=∑_{j<h} 2 arcsin(aⱼx). Let f have derivative g on [u,v]⊆[0,1/2] with |g(z)−g(y)|≤W|z²−y²| for W≥0. For y in this interval and integer w≥1 with |g(y)|+4(w+1)≤Pᵢ′(y), some 1≤h≤i−w and real sign s satisfy |f(x)−f(y)−s(Pₕ(x)−Pₕ(y))|≤(4+2v(W+8i)|x−y|)|x−y| throughout the interval.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleTrack
open Real CradleSlope

lemma factor_bounds {a y : ℝ} (pa : 1/4 ≤ a) (sa : a ≤ 1)
    (py : 0 ≤ y) (sy : y ≤ 1/2) :
    1/2 ≤ 2*a*CradleSlope.factor a y ∧ 2*a*CradleSlope.factor a y ≤ 4 := by
  obtain ⟨lo,hi⟩ := CradleSlope.excess pa sa py sy
  have l : 1 ≤ CradleSlope.factor a y := by nlinarith
  have u : CradleSlope.factor a y ≤ 2 := by nlinarith
  constructor <;> nlinarith

lemma mv {f g : ℝ → ℝ} {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h : ∀ z ∈ Set.Icc a b, HasDerivAt f (g z) z) (y : ℝ) (hy : y ∈ Set.Icc a b) :
    ∃ z ∈ Set.Icc a b, |z-y| ≤ |x-y| ∧ f x-f y=g z*(x-y) := by
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · have sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hy.2
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f g hxy
      (fun t ht => (h t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => h t (sub ⟨ht.1.le,ht.2.le⟩))
    rw [eq_div_iff (by linarith : y-x ≠ 0)] at eq
    exact ⟨z,sub ⟨hz.1.le,hz.2.le⟩,by rw [abs_of_neg (by linarith [hz.2] : z-y < 0),
      abs_of_neg (by linarith : x-y < 0)];linarith [hz.1],by linarith⟩
  · exact ⟨x,⟨ha,hb⟩,le_rfl,by simp⟩
  · have sub : Set.Icc y x ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hb
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f g hxy
      (fun t ht => (h t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => h t (sub ⟨ht.1.le,ht.2.le⟩))
    rw [eq_div_iff (by linarith : x-y ≠ 0)] at eq
    exact ⟨z,sub ⟨hz.1.le,hz.2.le⟩,by rw [abs_of_pos (by linarith [hz.1] : 0 < z-y),
      abs_of_pos (by linarith : 0 < x-y)];linarith [hz.2],eq.symm⟩

end CradleTrack
open CradleTrack

theorem cradle_local_phase_tracking {i w : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < i, 1/4 ≤ a j ∧ a j ≤ 1)
    (pw : 1 ≤ w) {u v W : ℝ} (pu : 0 ≤ u) (sv : v ≤ 1/2) (pW : 0 ≤ W)
    (f g : ℝ → ℝ) (df : ∀ z ∈ Set.Icc u v, HasDerivAt f (g z) z)
    (dg : ∀ z ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, |g z-g y| ≤ W*|z^2-y^2|)
    (y : ℝ) (hy : y ∈ Set.Icc u v)
    (slack : |g y|+4*((w:ℝ)+1) ≤
      ∑ j ∈ Finset.range i, 2*a j*(1/Real.sqrt (1-(a j*y)^2))) :
    let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
    ∃ (h : ℕ) (s : ℝ), 1 ≤ h ∧ h+w ≤ i ∧ |s|=1 ∧
      ∀ x ∈ Set.Icc u v, |f x-f y-s*(P h x-P h y)| ≤
        (4+(W+8*i)*(2*v*|x-y|))*|x-y| := by
  intro P
  let D := CradleSlope.slope a
  have py := pu.trans hy.1
  have sy := hy.2.trans sv
  have pv := py.trans hy.2
  obtain ⟨h,ph,sh,err⟩ := cradle_carrier_row_choice (i:=i) (fun j => 2*a j*CradleSlope.factor (a j) y)
    (fun j hj => CradleTrack.factor_bounds (ha j hj).1 (ha j hj).2 py sy) (g y) pw slack
  have hi : h ≤ i := by omega
  change |D h y-(|g y|)| ≤ 4 at err
  obtain ⟨s,hs,sg⟩ : ∃ s : ℝ, |s|=1 ∧ g y=s*|g y| := by
    rcases le_total 0 (g y) with e|e
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg e]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos e];ring⟩
  refine ⟨h,s,ph,sh,hs,?_⟩
  have hh := cradle_arcsine_slope_control a ha h hi
  have sub (z) (hz : z ∈ Set.Icc u v) := hh.2.2 z (pu.trans hz.1) (hz.2.trans sv)
  have drv (z) (hz : z ∈ Set.Icc u v) :
      HasDerivAt (fun t => f t-s*P h t) (g z-s*D h z) z :=
    (df z hz).sub ((sub z hz).1.const_mul s)
  intro x hx
  obtain ⟨z,hz,hd,he⟩ := CradleTrack.mv hx.1 hx.2 drv y hy
  have dev : |z^2-y^2| ≤ 2*v*|x-y| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith [hz.1] : 0 ≤ z+y)]
    exact mul_le_mul (by linarith [hz.2,hy.2]) hd (abs_nonneg _) (by positivity)
  have mass : D h 0 ≤ 2*i := hh.2.1.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi : (h:ℝ) ≤ i) (by norm_num))
  have c : |D h z-D h y| ≤ 8*i*(2*v*|x-y|) := by
    apply ((sub z hz).2.2.2 y py sy).trans
    have mul := mul_le_mul mass (mul_le_mul_of_nonneg_left dev (by norm_num : (0:ℝ) ≤ 4))
      (by positivity) (by positivity)
    exact mul.trans (by linarith)
  have a0 : |(|g y|)-D h y| ≤ 4 := by rwa [abs_sub_comm]
  have b : |g z-s*D h z| ≤ 4+(W+8*i)*(2*v*|x-y|) := by
    have b1 := (dg z hz y hy).trans (mul_le_mul_of_nonneg_left dev pW)
    have b2 : |g y-s*D h y| ≤ 4 := by
      calc
        _ = |s*(|g y|-D h y)| := by rw [mul_sub,← sg]
        _ ≤ 4 := by rw [abs_mul,hs,one_mul];exact a0
    have b3 : |s*D h y-s*D h z| ≤ 8*i*(2*v*|x-y|) := by
      rw [← mul_sub,abs_mul,hs,one_mul,abs_sub_comm]; exact c
    linarith only [b1,b2,b3,abs_sub_le (g z) (g y) (s*D h z),
      abs_sub_le (g y) (s*D h y) (s*D h z)]
  change f x-s*P h x-(f y-s*P h y)=(g z-s*D h z)*(x-y) at he
  rw [show f x-f y-s*(P h x-P h y)=(g z-s*D h z)*(x-y) by linarith only [he],abs_mul]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
