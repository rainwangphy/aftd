import AFTD.Prelude
import AFTD.Kb.Physics.CradleAdaptiveCarrierEnvelope
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_local_wave_synthesis

Topic: classical_mechanics   Node: 5b9479d0a3f6

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. At every sample choose a row and sign approximating the target phase increments. Combine its two polynomials with a real rotation by the initial phase difference and multiply by the local cutoff. Apply adaptive quadrature, using zero local error outside the support.

For M≥1 and positive L,a with M²a≥2L², local pairs of degree at most 2h+1 approximate cosines and sines within combined error E and track signed phase increments of f to error e on balls of radius Lδ wherever χ is nonzero. Assume |χ|≤1 with oscillation ≤η on that radius, and χ cos f even. A polynomial p in the squared argument of degree ≤h+3M, zero at −a and −2a, and row indices r(k)≤h then exist. For |x|≤L let B bound |χ(x)| and the sum of absolute row values for each sampled row at ±x. The absolute error from χ cos f is at most 4(E+e+η+48B/(Mδ)²)+6L²/(M²a). If χ vanishes within Ld of both signs of x, the absolute value of p(x²) is at most 192B/(Md)².
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleSynthesis
open Real Polynomial
noncomputable section

lemma rotate {r t φ θ w s E e : ℝ} (hs : |s|=1)
    (wave : |r-cos φ|+|t-sin φ| ≤ E) (res : |θ-w-s*φ| ≤ e) :
    |cos w*r-s*sin w*t-cos θ| ≤ E+e := by
  have h : cos (w+s*φ)=cos w*cos φ-s*sin w*sin φ := by
    rcases abs_eq (by norm_num : (0:ℝ)≤1) |>.mp hs with h|h <;>
      rw [h,cos_add] <;> simp
  have u : |cos (w+s*φ)-cos θ| ≤ e := by
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [abs_sub_comm,←sub_sub]
    exact res
  have m : |s*sin w| ≤ 1 := by rw [abs_mul,hs,one_mul]; exact Real.abs_sin_le_one _
  have a := mul_le_of_le_one_left (abs_nonneg (r-cos φ)) (Real.abs_cos_le_one w)
  have b := mul_le_of_le_one_left (abs_nonneg (t-sin φ)) m
  rw [← abs_mul] at a b
  rw [h] at u
  rw [abs_le] at a b u ⊢
  constructor <;> linarith only [wave,a,b,u]

lemma weighted {r a b t E η : ℝ} (pa : |a| ≤ 1) (pt : |t| ≤ 1)
    (pr : |r-t| ≤ E) (pv : |a-b| ≤ η) :
    |a*r-b*t| ≤ E+η := by
  rw [show a*r-b*t=a*(r-t)+(a-b)*t by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) pa).trans pr)
    ((mul_le_of_le_one_right (abs_nonneg _) pt).trans pv)

lemma coarse {r t s a f w B : ℝ} (hs : |s|=1) (pa : |a| ≤ 1)
    (p : |r|+|t| ≤ B) (b : |f| ≤ B) : |a*(cos w*r-s*sin w*t)-f| ≤ 2*B := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have m : |s*sin w| ≤ 1 := by rw [abs_mul,hs,one_mul]; exact Real.abs_sin_le_one _
  have u := mul_le_of_le_one_left (abs_nonneg r) (Real.abs_cos_le_one w)
  have v := mul_le_of_le_one_left (abs_nonneg t) m
  rw [←abs_mul] at u v
  linarith only [u,v,abs_sub (cos w*r) (s*sin w*t),p,b,
    mul_le_of_le_one_left (abs_nonneg (cos w*r-s*sin w*t)) pa]

end
end CradleSynthesis

theorem cradle_local_wave_synthesis {M h : ℕ} (pm : 1 ≤ M)
    {L a δ E e η : ℝ} (pl : 0 < L) (pa : 0 < a) (hm : 1 ≤ (M:ℝ)^2*(a/(2*L^2)))
    (pd : 0 < δ) (pE : 0 ≤ E) (pe : 0 ≤ e) (pη : 0 ≤ η)
    (χ f : ℝ → ℝ) (sc : ∀ x, |χ x| ≤ 1)
    (ev : ∀ x, χ (-x)*Real.cos (f (-x))=χ x*Real.cos (f x))
    (near : ∀ x y, |x-y| ≤ L*δ → |χ y-χ x| ≤ η)
    (P : ℕ → ℝ → ℝ) (R T : ℕ → Polynomial ℝ)
    (deg : ∀ i ≤ h, (R i).natDegree ≤ 2*h+1 ∧ (T i).natDegree ≤ 2*h+1)
    (track : ∀ y, |y| ≤ L → χ y ≠ 0 →
      ∃ (i : ℕ) (s : ℝ), i ≤ h ∧ |s|=1 ∧ ∀ x, |x-y| ≤ L*δ →
        |(R i).eval x-Real.cos (P i x)|+|(T i).eval x-Real.sin (P i x)| ≤ E ∧
        |f x-f y-s*(P i x-P i y)| ≤ e) :
    ∃ (p : Polynomial ℝ) (r : ℤ → ℕ), p.natDegree ≤ h+3*M ∧
      p.eval (-a)=0 ∧ p.eval (-(2*a))=0 ∧ (∀ k, r k ≤ h) ∧
      ∀ x : ℝ, |x| ≤ L → ∀ B : ℝ, |χ x| ≤ B →
        (∀ z : ℝ, |z|=|x| → ∀ k ∈ Finset.Icc (-(M:ℤ)) (M:ℤ),
          |(R (r k)).eval z|+|(T (r k)).eval z| ≤ B) →
        |p.eval (x^2)-χ x*Real.cos (f x)| ≤
          4*(E+e+η+48*B/((M:ℝ)*δ)^2)+3/((M:ℝ)^2*(a/(2*L^2))) ∧
        ∀ d : ℝ, 0 < d → (∀ y : ℝ, |(|x|)-(|y|)| ≤ L*d → χ y=0) →
          |p.eval (x^2)| ≤ 192*B/((M:ℝ)*d)^2 := by
  classical
  let F := fun x => χ x*Real.cos (f x)
  have bF (x : ℝ) : |F x| ≤ |χ x| := by
    unfold F; rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have ex (y : ℝ) : ∃ (i : ℕ) (s : ℝ), i ≤ h ∧ |s|=1 ∧
      (|y| ≤ L → χ y ≠ 0 → ∀ x, |x-y| ≤ L*δ →
        |(R i).eval x-Real.cos (P i x)|+|(T i).eval x-Real.sin (P i x)| ≤ E ∧
        |f x-f y-s*(P i x-P i y)| ≤ e) := by
    by_cases b : |y| ≤ L ∧ χ y ≠ 0
    · obtain ⟨i,s,hi,hs,z⟩ := track y b.1 b.2
      exact ⟨i,s,hi,hs,fun _ _ => z⟩
    exact ⟨0,1,Nat.zero_le _,abs_one,fun h1 h2 => (b ⟨h1,h2⟩).elim⟩
  choose i s si ss fit using ex
  let w y := f y-s y*P (i y) y
  let p y := Polynomial.C (χ y)*(Polynomial.C (Real.cos (w y))*R (i y) -
    Polynomial.C (s y*Real.sin (w y))*T (i y))
  have dp (y) (_ : |y| ≤ L) : (p y).natDegree ≤ 2*h+1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (deg _ (si y)).1)
      ((Polynomial.natDegree_C_mul_le _ _).trans (deg _ (si y)).2)))
  have eq (y z) : (p y).eval z=χ y*(Real.cos (w y)*(R (i y)).eval z -
      s y*Real.sin (w y)*(T (i y)).eval z) := by
    simp only [p,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C]
  have loc (z y : ℝ) (ly : |y| ≤ L) (hy : |z-y| ≤ L*δ) :
      |(p y).eval z-F z| ≤ E+e+η := by
    rw [eq]
    by_cases c : χ y = 0
    · rw [c,zero_mul,zero_sub,abs_neg]
      have u := near z y hy
      rw [c,zero_sub,abs_neg] at u
      exact (bF z).trans (by linarith)
    obtain ⟨u,v⟩ := fit y ly c z hy
    have hv : |f z-w y-s y*P (i y) z| ≤ e := by
      unfold w
      rwa [show f z-(f y-s y*P (i y) y)-s y*P (i y) z =
        f z-f y-s y*(P (i y) z-P (i y) y) by ring]
    exact CradleSynthesis.weighted (sc y) (Real.abs_cos_le_one _)
      (CradleSynthesis.rotate (ss y) u hv) (near z y hy)
  obtain ⟨A,ha,h1,h2,hA⟩ := cradle_adaptive_carrier_envelope pm pl pa hm F ev p dp
  let Y (k : ℤ) := L*Real.cos (-(2*Real.pi*((k:ℝ)/(2*M+1))))
  have ly (k) : |Y k| ≤ L := by
    unfold Y
    rw [abs_mul,abs_of_pos pl]
    exact mul_le_of_le_one_right pl.le (Real.abs_cos_le_one _)
  refine ⟨A,fun k => i (Y k),ha,h1,h2,fun _ => si _,?_⟩
  intro x hx B bx b
  have pb := (abs_nonneg _).trans bx
  have hd (z : ℝ) (hz : |z|=|x|) (k) (hk : k ∈ Icc (-(M:ℤ)) (M:ℤ)) :
      |(p (Y k)).eval z-F z| ≤ 2*B := by
    have he : F z=F x := by
      rcases abs_eq_abs.mp hz with rfl|e
      · rfl
      rw [e]; exact ev x
    rw [eq]
    exact CradleSynthesis.coarse (ss _) (sc _) (b z hz k hk) (by rw [he];exact (bF x).trans bx)
  constructor
  · have app := hA x hx δ (E+e+η) (2*B) pd (by positivity) (by positivity)
      (fun z hz k hk => ⟨hd z hz k hk,loc z (Y k) (ly k)⟩)
    have last := mul_le_of_le_one_right
      (by positivity : 0 ≤ 3/((M:ℝ)^2*(a/(2*L^2)))) ((bF x).trans (sc x))
    change |A.eval (x^2)-F x| ≤ _
    rw [show 24*(2*B)=48*B by ring] at app
    exact app.trans (add_le_add le_rfl last)
  intro d pD zero
  have fx : F x=0 := by
    unfold F; rw [zero x (by rw [sub_self,abs_zero];positivity),zero_mul]
  have app := hA x hx d 0 (2*B) pD le_rfl (by positivity) (by
    intro z hz k hk
    refine ⟨hd z hz k hk,?_⟩
    change |z-Y k| ≤ _ → |(p (Y k)).eval z-F z| ≤ _
    intro h
    have he : χ (Y k)=0 := zero _ (by rw [← hz]; exact (abs_abs_sub_abs_le _ _).trans h)
    have gz : χ z=0 := zero _ (by rw [hz,sub_self,abs_zero]; positivity)
    simp [eq,he,F,gz])
  rw [fx,sub_zero,abs_zero] at app
  exact app.trans (le_of_eq (by ring))
