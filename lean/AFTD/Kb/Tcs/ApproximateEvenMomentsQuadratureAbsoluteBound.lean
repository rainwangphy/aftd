import AFTD.Prelude
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# approximate_even_moments_quadrature_absolute_bound

Topic: online_algorithms   Node: 80b9f9b07aed

Provenance: helper lemma. Helper for the arbitrary-order quadrature argument for OP-3053, derived here.

If the even moments of a sequence of finite nonnegative weighted rules converge through degree 4r−2 to those of a fixed rule supported among r positive radii, its mean absolute value is eventually below every strict upper bound on the mean radius of the fixed rule. Extra or repeated listed radii are permitted.
-/

open Finset Filter Polynomial
open scoped Topology

private theorem finite_poly_even_eval_sum {V : Type*} [Fintype V] (P : ℝ[X]) (d : ℕ) (deg : P.natDegree < d) (p u : V → ℝ) :
      (∑ i, p i * P.eval ((u i)^2)) =
      ∑ h ∈ range d, P.coeff h * ∑ i, p i * ((u i)^2)^h := by
    simp only [Polynomial.eval_eq_sum_range' deg, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro i _
    ring
private inductive positive_shift_fraction : (ℝ → ℝ) → Prop where
  | const (c : ℝ) (hc : 0 ≤ c) : positive_shift_fraction (fun _ => c)
  | recip (b : ℝ) (hb : 0 < b) : positive_shift_fraction (fun z => (z+b)⁻¹)
  | plus {f g} : positive_shift_fraction f → positive_shift_fraction g →
      positive_shift_fraction (fun z => f z + g z)
  | times {f g} : positive_shift_fraction f → positive_shift_fraction g →
      positive_shift_fraction (fun z => f z * g z)

private theorem positive_shift_fraction_nonnegative {f : ℝ → ℝ} (hf : positive_shift_fraction f)
    (z : ℝ) (hz : 0 ≤ z) : 0 ≤ f z := by
  induction hf with
  | const c hc => exact hc
  | recip b hb => exact inv_nonneg.mpr (add_nonneg hz hb.le)
  | plus _ _ h g => exact add_nonneg h g
  | times _ _ h g => exact mul_nonneg h g

private theorem positive_shift_fraction_divided {f : ℝ → ℝ} (hf : positive_shift_fraction f)
    (a : ℝ) (ha : 0 < a) :
    ∃ g : ℝ → ℝ, positive_shift_fraction g ∧
      ∀ z, 0 ≤ z → f z = f a - (z^2-a^2)*g z := by
  induction hf with
  | const c hc =>
    exact ⟨fun _ => 0,.const 0 le_rfl,fun z _ => by ring⟩
  | recip b hb =>
    refine ⟨fun z => (a+b)⁻¹*((z+b)⁻¹*(z+a)⁻¹),
      .times (.const _ (by positivity)) (.times (.recip b hb) (.recip a ha)),?_⟩
    intro z hz
    have ab : a+b ≠ 0 := by positivity
    have zb : z+b ≠ 0 := by positivity
    have za : z+a ≠ 0 := by positivity
    field_simp <;> ring
  | @plus f g hf hg ihf ihg =>
    obtain ⟨p,hp,ep⟩ := ihf
    obtain ⟨q,hq,eq⟩ := ihg
    exact ⟨fun z => p z+q z,.plus hp hq, fun z hz => by
      dsimp only; linarith only [ep z hz,eq z hz]⟩
  | @times f g hf hg ihf ihg =>
    obtain ⟨p,hp,ep⟩ := ihf
    obtain ⟨q,hq,eq⟩ := ihg
    refine ⟨fun z => p z * g a + f z * q z,
      .plus (.times hp (.const _ (positive_shift_fraction_nonnegative hg a ha.le))) (.times hf hq),?_⟩
    intro z hz
    dsimp only
    linear_combination (g a)*(ep z hz) + (f z)*(eq z hz)

private theorem positive_radii_majorant_remainder (a : ℝ) (ha : 0 < a) (s : List ℝ)
    (hs : ∀ x ∈ s, 0 < x) :
    ∃ (P D : ℝ[X]) (f : ℝ → ℝ), positive_shift_fraction f ∧
      P.natDegree < 2*(s.length+1) ∧ D.natDegree ≤ 2*(s.length+1) ∧
      (∀ z, 0 ≤ z → 0 ≤ D.eval (z^2)) ∧ (∀ u ∈ a::s, D.eval (u^2) = 0) ∧
      ∀ z, 0 ≤ z → P.eval (z^2)-z = D.eval (z^2)*f z := by
  induction s with
  | nil =>
    let X₀ : ℝ[X] := X - C (a^2)
    have deg : X₀.natDegree = 1 := natDegree_X_sub_C _
    let f (z : ℝ) := (z+a)⁻¹
    obtain ⟨g,hg,eg⟩ := positive_shift_fraction_divided (positive_shift_fraction.recip a ha) a ha
    refine ⟨C a + X₀*C (f a), X₀^2, g, hg, ?_, ?_, ?_, ?_, ?_⟩
    · have h₁ := natDegree_mul_C_le X₀ (f a)
      have h₂ := natDegree_add_le (C a) (X₀*C (f a))
      simp only [List.length_nil,zero_add,Nat.mul_one,natDegree_C] at *
      omega
    · have h := natDegree_pow_le (p := X₀) (n := 2)
      simpa [deg] using h
    · intro z hz; simp [X₀] <;> positivity
    · intro u h; simp at h; subst u; simp [X₀]
    · intro z hz
      have Z : z+a ≠ 0 := by positivity
      have root : z-a = (z^2-a^2)*f z := by dsimp [f]; field_simp <;> ring
      have E : f z = f a - (z^2-a^2)*g z := eg z hz
      simp only [X₀,eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_pow]
      linear_combination -root - (z^2-a^2)*E
  | cons x xs ih =>
    have hx := hs x (by simp)
    obtain ⟨P,D,f,hf,degP,degD,pos,zeros,old⟩ := ih (fun u hu => hs u (by simp [hu]))
    obtain ⟨g,hg,eg⟩ := positive_shift_fraction_divided hf x hx
    obtain ⟨h,hh,eh⟩ := positive_shift_fraction_divided hg x hx
    let Y : ℝ[X] := X - C (x^2)
    have degY : Y.natDegree = 1 := natDegree_X_sub_C _
    let B : ℝ[X] := C (f x) - Y*C (g x)
    have degB : B.natDegree ≤ 1 := by
      have h₁ := natDegree_mul_C_le Y (g x)
      have h₂ := natDegree_sub_le (C (f x)) (Y*C (g x))
      simp only [natDegree_C] at h₂
      dsimp only [B]; omega
    refine ⟨P-D*B,D*Y^2,h,hh,?_,?_,?_,?_,?_⟩
    · have h₁ := natDegree_mul_le (p := D) (q := B)
      have h₂ := natDegree_sub_le P (D*B)
      simp only [List.length_cons]; omega
    · have h₁ := natDegree_pow_le (p := Y) (n := 2)
      have h₂ := natDegree_mul_le (p := D) (q := Y^2)
      simp only [List.length_cons]; omega
    · intro z hz
      rw [eval_mul,eval_pow]
      exact mul_nonneg (pos z hz) (sq_nonneg _)
    · intro u hu
      rcases List.mem_cons.mp hu with ua|uxs
      · simp [zeros u (by simp [ua])]
      · rcases List.mem_cons.mp uxs with ux|uls
        · subst u; simp [Y]
        · simp [zeros u (by simp [uls])]
    · intro z hz
      simp only [B,Y,eval_sub,eval_C,eval_mul,eval_pow,eval_X]
      linear_combination old z hz + (D.eval (z^2))*(eg z hz) -
        (D.eval (z^2))*(z^2-x^2)*(eh z hz)

private theorem positive_radii_absolute_polynomial_majorant (a : ℝ) (ha : 0 < a) (s : List ℝ)
    (hs : ∀ x ∈ s, 0 < x) :
    ∃ P : ℝ[X], P.natDegree < 2*(s.length+1) ∧
      (∀ z : ℝ, |z| ≤ P.eval (z^2)) ∧ ∀ u ∈ a::s, P.eval (u^2) = u := by
  obtain ⟨P,D,f,hf,deg,_,nonneg,zeros,remainder⟩ := positive_radii_majorant_remainder a ha s hs
  refine ⟨P,deg,?_,?_⟩
  · intro z
    have h := remainder |z| (abs_nonneg z)
    rw [sq_abs] at h
    linarith only [h,mul_nonneg (by simpa using nonneg |z| (abs_nonneg z))
      (positive_shift_fraction_nonnegative hf |z| (abs_nonneg z))]
  · intro u hu
    have up : 0 ≤ u := by
      rcases List.mem_cons.mp hu with eq|mem
      · simpa [eq] using ha.le
      · exact (hs u mem).le
    have h := remainder u up
    rw [zeros u hu,zero_mul] at h
    linarith

theorem approximate_even_moments_quadrature_absolute_bound
    {J : Type*} [Fintype J] (a : ℝ) (ha : 0 < a) (s : List ℝ) (hs : ∀ x ∈ s, 0 < x)
    (r v : J → ℝ) (hr : ∀ j, r j ∈ a::s)
    (n : ℕ → ℕ) (w z : (k : ℕ) → Fin (n k) → ℝ) (hw : ∀ k i, 0 ≤ w k i)
    (hm : ∀ h < 2*(s.length+1),
      Tendsto (fun k => ∑ i, w k i * ((z k i)^2)^h) atTop
        (𝓝 (∑ j, v j * ((r j)^2)^h)))
    (b : ℝ) (hb : (∑ j, v j * r j) < b) :
    ∀ᶠ k : ℕ in atTop, (∑ i, w k i * |z k i|) < b := by
  obtain ⟨P,deg,major,exactAt⟩ := positive_radii_absolute_polynomial_majorant a ha s hs
  let d := 2*(s.length+1)
  have lim := tendsto_finsetSum (range d) (fun h hh => (hm h (mem_range.mp hh)).const_mul (P.coeff h))
  have target : (∑ h ∈ range d, P.coeff h * ∑ j, v j * ((r j)^2)^h) = ∑ j, v j * r j := by
    rw [← finite_poly_even_eval_sum P d deg v r]
    simp only [fun j => exactAt (r j) (hr j)]
  rw [target] at lim
  filter_upwards [lim.eventually (Iio_mem_nhds hb)] with k hk
  apply lt_of_le_of_lt _ hk
  rw [← finite_poly_even_eval_sum P d deg (w k) (z k)]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (major _) (hw k i))
