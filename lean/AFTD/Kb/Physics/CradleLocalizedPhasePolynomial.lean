import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrackingRadius
import AFTD.Kb.Physics.CradleLocalPhaseTracking
import AFTD.Kb.Physics.CradleLocalWaveSynthesis
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_localized_phase_polynomial

Topic: classical_mechanics   Node: 145bd212a74e

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Take a different lower row at each quadrature point by local phase tracking. Match the phase exactly at the center using a rotation. Allow zero templates beyond the support and apply the adaptive envelope at a radius set by the slope margin.

Let M≥16, X>0, MX≤1/2, UX≥M⁶⁴, (W+8i)X²≤16U and b≥X². On [X/M,MX] suppose f has derivative g with |g(z)−g(y)|≤W|z²−y²| and |g|+U/(64M⁴)≤1000+Pᵢ′, for Pₕ(x)=∑_{j<h} 2 arcsin(aⱼx), 1/4≤aⱼ≤1. Suppose rows Rₕ,Tₕ of degree at most 2h+1 approximate cos Pₕ,sin Pₕ for h<i with combined error E on both signs of the interval. Let i≥1, |χ|≤1 supported on [2X/M,MX/2] with Lipschitz constant M/X. There is a polynomial p of degree ≤i zero at −b and −2b, and 2D+1 selected rows with DX≥M⁵⁶. For |x|≤8 and B≥1 bounding |R|+|T| on the selected rows at ±x, |p(x²)−χ(|x|) cos f(|x|)|≤4E+13000B/M¹². If χ(|y|)=0 whenever the absolute values of y and x differ by ≤8d with d>0, then |p(x²)|≤192B/(Dd)².
-/

open Finset
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000
namespace CradlePlace
open Real

lemma extend {u v r : ℝ} (pu : 0 < u) (rv : r ≤ u) (_uv : 2*u ≤ v)
    {x y : ℝ} (ly : 2*u ≤ |y|) (uy : |y| ≤ v/2) (xy : |x-y| ≤ r) :
    |x| ∈ Set.Icc u v ∧ |y| ∈ Set.Icc u v ∧ (x < 0 ↔ y < 0) := by
  have h := (abs_abs_sub_abs_le _ _).trans xy
  rw [abs_le] at h xy
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  by_cases b : y < 0
  · rw [abs_of_neg b] at ly
    exact iff_of_true (by linarith) b
  rw [abs_of_nonneg (le_of_not_gt b)] at ly
  exact iff_of_false (by linarith) b

lemma size {M X r : ℝ} (m : 16 ≤ M) (p : 0 < X) (h : M*r/X ≤ 1/M^40) :
    r ≤ X/M ∧ 2*(X/M) ≤ M*X := by
  have pm : 0 < M := by linarith
  have one := one_le_pow₀ (n:=40) (show 1 ≤ M by linarith)
  have e : M*r/X ≤ 1 := h.trans ((div_le_one (by positivity)).mpr one)
  rw [div_le_iff₀ p] at e
  rw [le_div_iff₀ pm,←mul_div_assoc,div_le_iff₀ pm]
  exact ⟨by linarith,by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ M^2 by nlinarith) p.le]⟩

lemma error {M X a D : ℝ} (m : 16 ≤ M) (_px : 0 < X)
    (ad : X^2 ≤ a) (dx : M^56 ≤ D*X) :
    M^12 ≤ D^2*(a/(2*8^2)) := by
  have m1 : 1 ≤ M := by linarith
  have h : M^112 ≤ (D*X)^2 := by
    rw [show 112=56*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) dx 2
  have h2 : 128 ≤ M^2 := by nlinarith
  have e := pow_le_pow_right₀ m1 (show 14 ≤ 112 by decide)
  linarith only [h,e,mul_le_mul_of_nonneg_left ad (sq_nonneg D),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ M^12 by positivity)]

end CradlePlace

theorem cradle_localized_phase_polynomial {i : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < i, 1/4 ≤ a j ∧ a j ≤ 1)
    {M X U W E b : ℝ} (pm : 16 ≤ M) (px : 0 < X) (sx : M*X ≤ 1/2)
    (large : M^64 ≤ U*X) (pw : 0 ≤ W) (dw : (W+8*i)*X^2 ≤ 16*U)
    (pE : 0 ≤ E) (lb : X^2 ≤ b) (χ f g : ℝ → ℝ)
    (band : ∀ y, χ y ≠ 0 → 2*(X/M) ≤ y ∧ y ≤ (M*X)/2)
    (sc : ∀ y, |χ y| ≤ 1) (lc : ∀ y z, |χ y-χ z| ≤ M*|y-z|/X)
    (df : ∀ z ∈ Set.Icc (X/M) (M*X), HasDerivAt f (g z) z)
    (dg : ∀ z ∈ Set.Icc (X/M) (M*X), ∀ y ∈ Set.Icc (X/M) (M*X),
      |g z-g y| ≤ W*|z^2-y^2|)
    (slack : ∀ y ∈ Set.Icc (X/M) (M*X), |g y| + U/(64*M^4) ≤
      1000+∑ j ∈ Finset.range i, 2*a j*(1/Real.sqrt (1-(a j*y)^2)))
    (R T : ℕ → Polynomial ℝ)
    (deg : ∀ h < i, (R h).natDegree ≤ 2*h+1 ∧ (T h).natDegree ≤ 2*h+1)
    (wave : ∀ h < i, ∀ x : ℝ, |x| ∈ Set.Icc (X/M) (M*X) →
      let θ := ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
      |(R h).eval x-Real.cos θ| + |(T h).eval x-Real.sin θ| ≤ E)
    (pi : 1 ≤ i) :
    ∃ (p : Polynomial ℝ) (D : ℕ) (r : ℤ → ℕ), p.natDegree ≤ i ∧
      p.eval (-b)=0 ∧ p.eval (-(2*b))=0 ∧ (∀ k, r k < i) ∧ M^56 ≤ D*X ∧
      ∀ x : ℝ, |x| ≤ 8 → ∀ B : ℝ, 1 ≤ B →
        (∀ z : ℝ, |z|=|x| → ∀ k ∈ Finset.Icc (-(D:ℤ)) (D:ℤ),
          |(R (r k)).eval z|+|(T (r k)).eval z| ≤ B) →
        |p.eval (x^2)-χ |x| *Real.cos (f |x|)| ≤ 4*E+13000*B/M^12 ∧
        ∀ d : ℝ, 0 < d → (∀ y : ℝ, |(|x|)-(|y|)| ≤ 8*d → χ |y|=0) →
          |p.eval (x^2)| ≤ 192*B/((D:ℝ)*d)^2 := by
  have m1 : 1 ≤ M := by linarith
  have m0 : 0 < M := by linarith
  have bx : 0 < b := lt_of_lt_of_le (by positivity) lb
  have xs : X ≤ 1 := by nlinarith
  obtain ⟨D,r,pD,pr,degD,dx,dr,small,modu⟩ := cradle_tracking_radius pm px xs large
  obtain ⟨sr,uv⟩ := CradlePlace.size pm px small
  have rem := modu (W+8*i) (by positivity) dw
  let u := X/M
  let v := M*X
  let δ := r/8
  have pu : 0 < u := by unfold u;positivity
  have pd : 0 < δ := by unfold δ;positivity
  have de : 8*δ=r := by unfold δ;ring
  let s := i-3*D
  have room : 3*D ≤ i := by
    have h := slack v ⟨by unfold v; linarith,le_rfl⟩
    have hi : (∑ j ∈ range i, 2*a j*(1/Real.sqrt (1-(a j*v)^2))) ≤ 4*i := by
      have hh := sum_le_sum (s:=range i)
        (fun j hj => (CradleTrack.factor_bounds (ha j (mem_range.mp hj)).1
          (ha j (mem_range.mp hj)).2 (show 0 ≤ v by unfold v;positivity) sx).2)
      simpa [CradleSlope.factor,mul_comm] using hh
    have eq : 3*(D:ℝ) ≤ i := by linarith only [h,hi,degD,abs_nonneg (g v)]
    exact_mod_cast eq
  have si : s < i := by unfold s;omega
  let P (h : ℕ) (x : ℝ) := ∑ j ∈ range h, 2*Real.arcsin (a j*x)
  have dp (h) (hs : h ≤ s) :
      (R h).natDegree ≤ 2*s+1 ∧ (T h).natDegree ≤ 2*s+1 := by
    obtain ⟨z,t⟩ := deg h (hs.trans_lt si)
    omega
  let c := fun y => χ |y|
  let F := fun y => f |y|
  have even (x) : c (-x)*Real.cos (F (-x))=c x*Real.cos (F x) := by simp [c,F]
  have cn (x y : ℝ) (hy : |x-y| ≤ 8*δ) : |c y-c x| ≤ 1/M^40 := by
    rw [de,abs_sub_comm] at hy
    exact (lc _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans hy) m0.le) px.le).trans small)
  have app (y : ℝ) (_ : |y| ≤ 8) (cy : c y ≠ 0) :
      ∃ (h : ℕ) (t : ℝ), h ≤ s ∧ |t|=1 ∧ ∀ x, |x-y| ≤ 8*δ →
        |(R h).eval x-Real.cos (P h x)|+|(T h).eval x-Real.sin (P h x)| ≤ E ∧
        |F x-F y-t*(P h x-P h y)| ≤ 1/M^30 := by
    obtain ⟨ly,ry⟩ := band |y| cy
    have hy : |y| ∈ Set.Icc u v := ⟨by unfold u;linarith,by unfold v;linarith⟩
    obtain ⟨h,t,_,hh,ht,hit⟩ := cradle_local_phase_tracking (w:=3*D)
      a ha (by omega) pu.le sx pw f g df dg |y| hy (by
        push_cast
        linarith only [slack _ hy,degD])
    refine ⟨h,if y < 0 then -t else t,by unfold s;omega,by split <;> simp [ht],?_⟩
    intro x xy
    rw [de] at xy
    obtain ⟨hx,_,sg⟩ := CradlePlace.extend pu sr uv ly ry xy
    refine ⟨wave _ (by omega) _ hx,?_⟩
    have dd := (abs_abs_sub_abs_le _ _).trans xy
    have est : |F x-F y-t*(P h |x|-P h |y|)| ≤ 1/M^30 := by
      apply (hit _ hx).trans
      apply le_trans _ rem
      gcongr
    have neg (z : ℝ) : P h (-z) = -P h z := by
      simp [P,mul_neg,Real.arcsin_neg,sum_neg_distrib]
    split
    · rename_i ny
      have ex : P h |x| = -P h x := by rw [abs_of_neg (sg.mpr ny),neg]
      have ey : P h |y| = -P h y := by rw [abs_of_neg ny,neg]
      rw [ex,ey] at est
      convert est using 2
      ring
    · rename_i ny
      have ex : P h |x| = P h x := by rw [abs_of_nonneg (le_of_not_gt (mt sg.mp ny))]
      have ey : P h |y| = P h y := by rw [abs_of_nonneg (le_of_not_gt ny)]
      rwa [ex,ey] at est
  have hq := CradlePlace.error pm px lb dx
  obtain ⟨p,j,hp,h1,h2,hj,h⟩ := cradle_local_wave_synthesis pD
    (by norm_num : (0:ℝ)<8) bx ((one_le_pow₀ m1).trans hq)
    pd pE (by positivity : 0 ≤ 1/M^30) (by positivity : 0 ≤ 1/M^40)
    c F (fun _ => sc _) even cn P R T dp app
  refine ⟨p,D,j,by unfold s at hp;omega,h1,h2,fun k => (hj k).trans_lt si,dx,?_⟩
  intro x hx B pb e
  obtain ⟨h0,h3⟩ := h x hx B ((sc _).trans pb) e
  refine ⟨h0.trans ?_,h3⟩
  have last : 3/((D:ℝ)^2*(b/(2*8^2))) ≤ 3/M^12 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hq
  have qd : ((D:ℝ)*δ)^2=M^12/64 := by
    unfold δ
    rw [←mul_div_assoc,dr,div_pow,←pow_mul]
    norm_num
  rw [qd]
  have a1 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ m1 (show 12 ≤ 30 by decide))
  have a2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ m1 (show 12 ≤ 40 by decide))
  have a3 : 1/M^12 ≤ B/M^12 := div_le_div_of_nonneg_right pb (by positivity)
  rw [show 48*B/(M^12/64)=3072*(B/M^12) by ring,show 13000*B/M^12=13000*(B/M^12) by ring]
  rw [show 3/M^12=3*(1/M^12) by ring] at last
  linarith only [a1,a2,a3,last,show 0 ≤ B/M^12 by positivity]
