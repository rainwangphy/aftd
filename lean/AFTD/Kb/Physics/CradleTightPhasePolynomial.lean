import AFTD.Prelude
import AFTD.Kb.Physics.CradleTightLocalPhaseTracking
import AFTD.Kb.Physics.CradleLocalizedPhasePolynomial
import AFTD.Kb.Physics.CradleLocalWaveSynthesis
import AFTD.Kb.Physics.CradleTrackingRadius
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Tcs.G

/-!
# cradle_tight_phase_polynomial

Topic: classical_mechanics   Node: 6e013d6d369d

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For the localized phase polynomial problem allow coefficients down to 1/400, (W+8i)X²≤10000U, and the derivative condition |g|+U/(64M⁴)≤10⁶+Pᵢ′. Under the stated cutoff, scale and wave hypotheses obtain a polynomial of degree at most i vanishing at −b and −2b, with error at most 4E+130000000B/M¹² on |x|≤800 when B≥1 bounds the selected row pairs there. If the absolute-value support has distance greater than 800d, the polynomial is bounded by 192B/(Dd)². The selected indices are below i and DX≥M⁵⁶.
-/

open Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 4100
namespace CradleWidePlace

theorem radius {M X U : ℝ} (pm : 16 ≤ M) (px : 0 < X)
    (sx : X ≤ 1) (large : M^64 ≤ U*X) :
    ∃ (D : ℕ) (r : ℝ), 1 ≤ D ∧ 0 < r ∧
      4*(3*(D:ℝ)+1)+1000000 ≤ U/(64*M^4) ∧
      M^56 ≤ D*X ∧ D*r=M^6 ∧ M*r/X ≤ 1/M^40 ∧
      ∀ W : ℝ, 0 ≤ W → W*X^2 ≤ 10000*U → (4+W*(2*(M*X)*r))*r ≤ 1/M^30 := by
  have m1 : 1 ≤ M := by linarith
  have m0 : 0 < M := by linarith
  have pU : 0 < U := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) large) px.le
  let D := ⌈M^56/X⌉₊ + ⌈U/(8192*M^4)⌉₊
  have da : M^56/X ≤ D := by
    unfold D
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
  have db : U/(8192*M^4) ≤ D := by
    unfold D
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  have du : (D:ℝ) < M^56/X+1+(U/(8192*M^4)+1) := by
    unfold D
    rw [Nat.cast_add]
    exact add_lt_add (Nat.ceil_lt_add_one (by positivity)) (Nat.ceil_lt_add_one (by positivity))
  have dx := (div_le_iff₀ px).mp da
  have dp : (0:ℝ) < D := lt_of_lt_of_le (by positivity) da
  let r := M^6/D
  have rp : 0 < r := by unfold r; positivity
  have dr : (D:ℝ)*r=M^6 := mul_div_cancel₀ _ dp.ne'
  have rt : M^50*r ≤ X := by
    apply le_of_mul_le_mul_right _ dp
    rw [mul_assoc,mul_comm r,dr,← pow_add,mul_comm X]
    exact dx
  have ru : U*r ≤ 8192*M^10 := by
    rw [div_le_iff₀ (by positivity)] at db
    have := mul_le_mul_of_nonneg_right db rp.le
    have eq := congrArg (fun z : ℝ => 8192*M^4*z) dr
    linarith only [this,eq]
  refine ⟨D,r,by exact_mod_cast dp,rp,?_,dx,dr,?_,?_⟩
  · have a : M^56/X ≤ U/(8192*M^4) := by
      rw [div_le_div_iff₀ px (by positivity)]
      have g : 8192 ≤ M^4 := (show (8192:ℝ) ≤ 16^4 by norm_num).trans (by gcongr)
      linarith only [large,mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ M^60 by positivity)]
    have b : 1000000 ≤ M^56/X := by
      rw [le_div_iff₀ px]
      have h : 1000000 ≤ M^56 := (show (1000000:ℝ) ≤ 16^5 by norm_num).trans
        ((pow_le_pow_left₀ (by norm_num) pm 5).trans (pow_le_pow_right₀ m1 (by decide)))
      linarith
    rw [show U/(64*M^4)=128*(U/(8192*M^4)) by ring]
    linarith only [a,b,du]
  · rw [div_le_div_iff₀ px (by positivity)]
    linarith only [rt,mul_le_mul_of_nonneg_right (pow_le_pow_right₀ m1
      (show 41 ≤ 50 by decide)) rp.le]
  intro W hw sw
  have e : W*X*r^2*M^50 ≤ 10000*U*r := by
    linarith only [mul_le_mul_of_nonneg_left rt (mul_nonneg hw (mul_pos px rp).le),
      mul_le_mul_of_nonneg_right sw rp.le]
  have bd : (4+W*(2*(M*X)*r))*r*M^50 ≤ 4+163840000*M^11 := by
    linarith only [rt,sx,mul_le_mul_of_nonneg_right e m0.le,
      mul_le_mul_of_nonneg_right ru m0.le]
  have g : 163840004 ≤ M^9 := (show (163840004:ℝ) ≤ 16^9 by norm_num).trans (by gcongr)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < M^20 by positivity)
  linarith only [bd,mul_le_mul_of_nonneg_left g (show 0 ≤ M^11 by positivity),
    one_le_pow₀ (n:=11) m1]
lemma error {M X a D : ℝ} (m : 16 ≤ M) (_px : 0 < X)
    (ad : X^2 ≤ a) (dx : M^56 ≤ D*X) :
    M^12 ≤ D^2*(a/(2*800^2)) := by
  have m1 : 1 ≤ M := by linarith
  have h : M^112 ≤ (D*X)^2 := by
    rw [show 112=56*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) dx 2
  have h2 : 1280000 ≤ M^6 := (show (1280000:ℝ) ≤ 16^6 by norm_num).trans (by gcongr)
  have e := pow_le_pow_right₀ m1 (show 18 ≤ 112 by decide)
  linarith only [h,e,mul_le_mul_of_nonneg_left ad (sq_nonneg D),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ M^12 by positivity)]

end CradleWidePlace

theorem cradle_tight_phase_polynomial {i : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < i, 1/400 ≤ a j ∧ a j ≤ 1)
    {M X U W E b : ℝ} (pm : 16 ≤ M) (px : 0 < X) (sx : M*X ≤ 1/2)
    (large : M^64 ≤ U*X) (pw : 0 ≤ W) (dw : (W+8*i)*X^2 ≤ 10000*U)
    (pE : 0 ≤ E) (lb : X^2 ≤ b) (χ f g : ℝ → ℝ)
    (band : ∀ y, χ y ≠ 0 → 2*(X/M) ≤ y ∧ y ≤ (M*X)/2)
    (sc : ∀ y, |χ y| ≤ 1) (lc : ∀ y z, |χ y-χ z| ≤ M*|y-z|/X)
    (df : ∀ z ∈ Set.Icc (X/M) (M*X), HasDerivAt f (g z) z)
    (dg : ∀ z ∈ Set.Icc (X/M) (M*X), ∀ y ∈ Set.Icc (X/M) (M*X),
      |g z-g y| ≤ W*|z^2-y^2|)
    (slack : ∀ y ∈ Set.Icc (X/M) (M*X), |g y| + U/(64*M^4) ≤
      1000000+∑ j ∈ Finset.range i, 2*a j*(1/Real.sqrt (1-(a j*y)^2)))
    (R T : ℕ → Polynomial ℝ)
    (deg : ∀ h < i, (R h).natDegree ≤ 2*h+1 ∧ (T h).natDegree ≤ 2*h+1)
    (wave : ∀ h < i, ∀ x : ℝ, |x| ∈ Set.Icc (X/M) (M*X) →
      let θ := ∑ j ∈ Finset.range h, 2*Real.arcsin (a j*x)
      |(R h).eval x-Real.cos θ| + |(T h).eval x-Real.sin θ| ≤ E)
    (pi : 1 ≤ i) :
    ∃ (p : Polynomial ℝ) (D : ℕ) (r : ℤ → ℕ), p.natDegree ≤ i ∧
      p.eval (-b)=0 ∧ p.eval (-(2*b))=0 ∧ (∀ k, r k < i) ∧ M^56 ≤ D*X ∧
      ∀ x : ℝ, |x| ≤ 800 → ∀ B : ℝ, 1 ≤ B →
        (∀ z : ℝ, |z|=|x| → ∀ k ∈ Finset.Icc (-(D:ℤ)) (D:ℤ),
          |(R (r k)).eval z|+|(T (r k)).eval z| ≤ B) →
        |p.eval (x^2)-χ |x| *Real.cos (f |x|)| ≤ 4*E+130000000*B/M^12 ∧
        ∀ d : ℝ, 0 < d → (∀ y : ℝ, |(|x|)-(|y|)| ≤ 800*d → χ |y|=0) →
          |p.eval (x^2)| ≤ 192*B/((D:ℝ)*d)^2 := by
  have m1 : 1 ≤ M := by linarith
  have m0 : 0 < M := by linarith
  have bx : 0 < b := lt_of_lt_of_le (by positivity) lb
  have xs : X ≤ 1 := by nlinarith
  obtain ⟨D,r,pD,pr,degD,dx,dr,small,modu⟩ := CradleWidePlace.radius pm px xs large
  obtain ⟨sr,uv⟩ := CradlePlace.size pm px small
  have rem := modu (W+8*i) (by positivity) dw
  let u := X/M
  let v := M*X
  let δ := r/800
  have pu : 0 < u := by unfold u;positivity
  have pd : 0 < δ := by unfold δ;positivity
  have de : 800*δ=r := by unfold δ;ring
  let s := i-3*D
  have room : 3*D ≤ i := by
    have h := slack v ⟨by unfold v; linarith,le_rfl⟩
    have hi : (∑ j ∈ range i, 2*a j*(1/Real.sqrt (1-(a j*v)^2))) ≤ 4*i := by
      have hh := sum_le_sum (s:=range i)
        (fun j hj => (CradleTightTrack.factor_bounds (ha j (mem_range.mp hj)).1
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
  have cn (x y : ℝ) (hy : |x-y| ≤ 800*δ) : |c y-c x| ≤ 1/M^40 := by
    rw [de,abs_sub_comm] at hy
    exact (lc _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le _ _).trans hy) m0.le) px.le).trans small)
  have app (y : ℝ) (_ : |y| ≤ 800) (cy : c y ≠ 0) :
      ∃ (h : ℕ) (t : ℝ), h ≤ s ∧ |t|=1 ∧ ∀ x, |x-y| ≤ 800*δ →
        |(R h).eval x-Real.cos (P h x)|+|(T h).eval x-Real.sin (P h x)| ≤ E ∧
        |F x-F y-t*(P h x-P h y)| ≤ 1/M^30 := by
    obtain ⟨ly,ry⟩ := band |y| cy
    have hy : |y| ∈ Set.Icc u v := ⟨by unfold u;linarith,by unfold v;linarith⟩
    obtain ⟨h,t,_,hh,ht,hit⟩ := cradle_tight_local_phase_tracking (w:=3*D)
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
  have hq := CradleWidePlace.error pm px lb dx
  obtain ⟨p,j,hp,h1,h2,hj,h⟩ := cradle_local_wave_synthesis pD
    (by norm_num : (0:ℝ)<800) bx ((one_le_pow₀ m1).trans hq)
    pd pE (by positivity : 0 ≤ 1/M^30) (by positivity : 0 ≤ 1/M^40)
    c F (fun _ => sc _) even cn P R T dp app
  refine ⟨p,D,j,by unfold s at hp;omega,h1,h2,fun k => (hj k).trans_lt si,dx,?_⟩
  intro x hx B pb e
  obtain ⟨h0,h3⟩ := h x hx B ((sc _).trans pb) e
  refine ⟨h0.trans ?_,h3⟩
  have last : 3/((D:ℝ)^2*(b/(2*800^2))) ≤ 3/M^12 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hq
  have qd : ((D:ℝ)*δ)^2=M^12/640000 := by
    unfold δ
    rw [←mul_div_assoc,dr,div_pow,←pow_mul]
    norm_num
  rw [qd]
  have a1 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ m1 (show 12 ≤ 30 by decide))
  have a2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ m1 (show 12 ≤ 40 by decide))
  have a3 : 1/M^12 ≤ B/M^12 := div_le_div_of_nonneg_right pb (by positivity)
  rw [show 48*B/(M^12/640000)=30720000*(B/M^12) by ring,show 130000000*B/M^12=130000000*(B/M^12) by ring]
  rw [show 3/M^12=3*(1/M^12) by ring] at last
  linarith only [a1,a2,a3,last,show 0 ≤ B/M^12 by positivity]
