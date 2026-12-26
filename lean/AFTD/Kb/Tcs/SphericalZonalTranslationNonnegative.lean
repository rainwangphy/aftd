import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040FixedCutoffOptimum
import AFTD.Kb.Tcs.Op4040ContactQuadrature

/-!
# spherical_zonal_translation_nonnegative

Topic: combinatorics   Node: bfb2fc3fbf99

Provenance: helper lemma. OP-4040, IN-2720. Ordinary spherical design linear program as in arXiv:2612.00830, for the unrestricted radial question extending arXiv:2612.17520. See the spherical case of the conjecture before (16) in https://doi.org/10.22405/2226-8383-2024-25-4-53-73.

For d≥3 a finite zonal series nonnegative on the closed interval from minus one to one remains nonnegative after multiplying its kth coefficient by the kth normalized zonal polynomial at any point of that interval.
-/

open Finset ZonalShift
namespace DesignTranslate
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200

def Poly (d n : ℕ) (P : ℝ → ℝ) :=
  ∃ f : ℕ → ℝ, ∀ z, spherical_zonal_series d n f z = P z

lemma more (d n m : ℕ) (h : n ≤ m) {P : ℝ → ℝ} (hp : Poly d n P) : Poly d m P := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨_, fun z => (DesignMass.extend d n m h f z).trans (hf z)⟩

lemma affine (d n : ℕ) (hd : 2 ≤ d) {P Q : ℝ → ℝ} (hp : Poly d n P) (hq : Poly d n Q)
    (a b c : ℝ) : Poly d (n+1) (fun z => (a+b*z)*P z+c*Q z) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := more d n (n+1) (by omega) hq
  let e (k : ℕ) := if k ≤ n then f k else 0
  have v (m) (hm : n ≤ m) (x : ℝ) : spherical_zonal_series d m e x=P x :=
    (DesignMass.extend d n m hm f x).trans (hf x)
  obtain ⟨u,_,_,hu⟩ := DesignMass.mulx d n hd e (fun j hj => if_neg (by omega))
  refine ⟨fun j => a*e j + b*u j + c*g j,fun x => ?_⟩
  calc
    _ = a*spherical_zonal_series d (n+1) e x + b*spherical_zonal_series d (n+1) u x +
        c*spherical_zonal_series d (n+1) g x := by
      simp only [spherical_zonal_series_eq_sum_term,add_mul,sum_add_distrib,mul_sum,mul_assoc]
    _ = _ := by rw [v _ (by omega),hu,hg,v _ le_rfl];ring

lemma compose (d r k : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) (a b : ℝ) :
    Poly r k (fun x => spherical_zonal_term d k (a+b*x)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      exact ⟨fun _ => 1,fun x => by
        simp [spherical_zonal_series_eq_sum_term,(spherical_zonal_term_one d 0 hd).2,
          (spherical_zonal_term_one r 0 hr).2]⟩
    | succ k =>
      have h := affine r k hr (ih k (by omega))
        (more r (k-1) k (by omega) (ih (k-1) (by omega)))
        (a/up d k) (b/up d k) (-(1-up d k)/up d k)
      obtain ⟨f,hf⟩ := h
      refine ⟨f,fun x => ?_⟩
      rw [hf]
      dsimp only
      have u := (ups d k hd).1
      field_simp
      linear_combination mulZ d k hd (a+b*x)

lemma part (r n : ℕ) (hr : 2 ≤ r) {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hu : ∀ j, 1 ≤ j → j ≤ n+1 → ∑ i ∈ s,w i*spherical_zonal_term r j (z i)=0)
    (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ s,w i*((1-(z i)^2)*deriv (spherical_zonal_term r k) (z i)-
      ((r:ℝ)-1)*z i*spherical_zonal_term r k (z i))=0 := by
  let U (j : ℕ) := ∑ i ∈ s,w i*spherical_zonal_term r j (z i)
  let a := (k:ℝ)+r-1
  have e : (∑ i ∈ s,w i*((1-(z i)^2)*deriv (spherical_zonal_term r k) (z i)-
      ((r:ℝ)-1)*z i*spherical_zonal_term r k (z i))) =
      ((k:ℝ)-a*(1-up r k))*U (k-1) - a*up r k*U (k+1) := by
    unfold U
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [(op4040_zonal_lowering r hr k (z i)).1, mul_assoc ((r:ℝ)-1),mulZ r k hr]
    unfold a
    ring
  rw [e,show U (k+1)=0 from hu _ (by omega) (by omega),mul_zero,sub_zero]
  rcases show k=0 ∨ k=1 ∨ 2 ≤ k by omega with h|h|h
  · simp [h,up]
  · have sc := DesignMass.first r hr
    rw [DesignMass.scale,DesignMass.scale,show up r 0=1 by simp [up],one_mul,div_one] at sc
    have hr' : (0:ℝ)<r := by exact_mod_cast (show 0 < r by omega)
    rw [h,sc]
    simp [a,h,hr'.ne']
  rw [show U (k-1)=0 from hu _ (by omega) (by omega),mul_zero]

lemma parts (r n : ℕ) (hr : 2 ≤ r) {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hu : ∀ j, 1 ≤ j → j ≤ n+1 → ∑ i ∈ s,w i*spherical_zonal_term r j (z i)=0)
    {P : ℝ → ℝ} (hp : Poly r n P) :
    ∑ i ∈ s,w i*((1-(z i)^2)*deriv P (z i)-((r:ℝ)-1)*z i*P (z i))=0 := by
  obtain ⟨f,hf⟩ := hp
  have pf : P = fun t => ∑ k ∈ range (n+1), f k*spherical_zonal_term r k t := by
    ext t
    rw [←hf,spherical_zonal_series_eq_sum_term]
  have dv (x : ℝ) : deriv P x =
      ∑ k ∈ range (n+1),f k*deriv (spherical_zonal_term r k) x := by
    rw [pf]
    exact (HasDerivAt.fun_sum (u := range (n+1)) fun k _ => ((smooth r k x).hasDerivAt.const_mul (f k))).deriv
  calc
    _ = ∑ k ∈ range (n+1), f k*(∑ i ∈ s,w i*((1-(z i)^2)*deriv (spherical_zonal_term r k) (z i)-
         ((r:ℝ)-1)*z i*spherical_zonal_term r k (z i))) := by
      simp only [dv,mul_sum]
      rw [sum_comm (s:=range (n+1)) (t:=s)]
      refine sum_congr rfl fun i _ => ?_
      rw [← hf,spherical_zonal_series_eq_sum_term,mul_sum,←sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = 0 := sum_eq_zero fun k hk => by
      rw [part r n hr s w z hu k (Nat.le_of_lt_succ (mem_range.mp hk)),mul_zero]

def Law (d k : ℕ) {ι : Type} (s : Finset ι) (w z : ι → ℝ) :=
  ∀ a b c e : ℝ, a^2+b^2=1 → c^2+e^2=1 →
    ∑ i ∈ s,w i*spherical_zonal_term d k (a*c+b*e*z i) =
    spherical_zonal_term d k a*spherical_zonal_term d k c

lemma turn (d k : ℕ) {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (h : Law d k s w z)
    (a b c e : ℝ) (hab : a^2+b^2=1) (hce : c^2+e^2=1) :
    (∑ i ∈ s,w i*((c-a*(a*c+b*e*z i))*deriv (spherical_zonal_term d k) (a*c+b*e*z i))) =
      (1-a^2)*deriv (spherical_zonal_term d k) a*spherical_zonal_term d k c := by
  let x (t : ℝ) := a*Real.cos t+b*Real.sin t
  let y (t : ℝ) := b*Real.cos t-a*Real.sin t
  have x0 : x 0=a := by simp [x]
  have y0 : y 0=b := by simp [y]
  have hx : HasDerivAt x b 0 := by
    simpa [x,Pi.add_def] using (((Real.hasDerivAt_cos 0).const_mul a).add ((Real.hasDerivAt_sin 0).const_mul b))
  have hy : HasDerivAt y (-a) 0 := by
    simpa [y,Pi.sub_def] using (((Real.hasDerivAt_cos 0).const_mul b).sub ((Real.hasDerivAt_sin 0).const_mul a))
  let P := spherical_zonal_term d k
  have r : (fun t : ℝ => ∑ i ∈ s,w i*P (x t*c+y t*e*z i)) =
      fun t => P (x t)*P c := by
    funext t
    refine h _ _ _ _ ?_ hce
    unfold x y
    linear_combination (Real.cos t^2+Real.sin t^2)*hab+Real.sin_sq_add_cos_sq t
  have dl : HasDerivAt (fun t : ℝ => ∑ i ∈ s,w i*P (x t*c+y t*e*z i))
      (∑ i ∈ s,w i*(deriv P (x 0*c+y 0*e*z i)*(b*c+ -a*e*z i))) 0 := by
    refine HasDerivAt.fun_sum (u:=s) fun i _ => ?_
    exact (((smooth d k _).hasDerivAt.comp 0
      ((hx.mul_const c).add ((hy.mul_const e).mul_const (z i)))).const_mul (w i))
  rw [r] at dl
  have dr : HasDerivAt (fun t : ℝ => P (x t)*P c) (deriv P (x 0)*b*P c) 0 :=
    (((smooth d k _).hasDerivAt.comp 0 hx).mul_const _)
  have val := dl.unique dr
  rw [x0,y0] at val
  have scaled := congrArg (fun t => b*t) val
  rw [mul_sum] at scaled
  have id (i) : c-a*(a*c+b*e*z i) = b*(b*c+ -a*e*z i) := by linear_combination -c*hab
  calc
    _ = ∑ i ∈ s,b*(w i*(deriv P (a*c+b*e*z i)*(b*c+ -a*e*z i))) := by
      refine sum_congr rfl fun i _ => ?_
      rw [id]
      unfold P
      ring
    _ = _ := by rw [scaled];unfold P;linear_combination deriv (spherical_zonal_term d k) a * spherical_zonal_term d k c * hab

lemma identity (d r k : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) (de : d=r+1) {ι : Type}
    (s : Finset ι) (w z : ι → ℝ)
    (hu : ∀ j, 1 ≤ j → j ≤ k+1 → ∑ i ∈ s,w i*spherical_zonal_term r j (z i)=0)
    (a b c e : ℝ) (hab : a^2+b^2=1) (hce : c^2+e^2=1) :
    let P := spherical_zonal_term d k
    let Q := spherical_zonal_term d (k-1)
    let t (i) := a*c+b*e*z i
    ((k:ℝ)+d-2)*(∑ i ∈ s,w i*(t i*P (t i))) =
      ((d:ℝ)-2)*a*c*(∑ i ∈ s,w i*P (t i))+(k:ℝ)*(∑ i ∈ s,w i*Q (t i))-
      a*(∑ i ∈ s,w i*((a-c*t i)*deriv P (t i)))-
      c*(∑ i ∈ s,w i*((c-a*t i)*deriv P (t i))) := by
  intro P Q t
  have h := parts r k hr s w z hu (compose d r k hd hr (a*c) (b*e))
  have dv (x : ℝ) :
      deriv (fun u => P (a*c+b*e*u)) x = deriv P (a*c+b*e*x)*(b*e) := by
    have dv1 : HasDerivAt (fun u : ℝ => a*c+b*e*u) (b*e) x := by
      simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (b*e)).const_add (a*c))
    exact ((smooth d k (a*c+b*e*x)).hasDerivAt.comp x dv1).deriv
  change (∑ i ∈ s,w i*((1-(z i)^2)*deriv (fun u => P (a*c+b*e*u)) (z i)-
    ((r:ℝ)-1)*z i*P (t i)))=0 at h
  simp only [dv] at h
  have dd : (d:ℝ)=r+1 := by exact_mod_cast de
  rw [←sub_eq_zero]
  apply Eq.trans _ (show -(b*e)*(∑ i ∈ s,w i*((1-(z i)^2)*(deriv P (a*c+b*e*z i)*(b*e))-
      ((r:ℝ)-1)*z i*P (t i)))=0 by rw [h,mul_zero])
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have j : (1-(z i)^2)*(b*e)^2 =
      1-(t i)^2-a*(a-c*t i)-c*(c-a*t i) := by
    unfold t
    linear_combination e^2*hab+(1-a^2)*hce
  have l : (1-(t i)^2)*deriv P (t i)=(k:ℝ)*(Q (t i)-t i*P (t i)) :=
    (op4040_zonal_lowering d hd k (t i)).1
  rw [dd]
  change _ = -(b*e)*(w i*((1-(z i)^2)*(deriv P (t i)*(b*e))-((r:ℝ)-1)*z i*P (t i)))
  have et : t i=a*c+b*e*z i := rfl
  linear_combination w i*deriv P (t i)*j + w i*l + w i*((r:ℝ)-1)*P (t i)*et

lemma recZ (d k : ℕ) (hd : 3 ≤ d) (x : ℝ) :
    ((k:ℝ)+d-2)*spherical_zonal_term d (k+1) x =
      (2*(k:ℝ)+d-2)*x*spherical_zonal_term d k x-(k:ℝ)*spherical_zonal_term d (k-1) x := by
  linear_combination (op4040_zonal_lowering d (by omega) k x).2

lemma law (d r k : ℕ) (hr : 2 ≤ r) (de : d=r+1) {ι : Type}
    (s : Finset ι) (w z : ι → ℝ) (h1 : ∑ i ∈ s,w i=1)
    (hu : ∀ j, 1 ≤ j → j ≤ k → ∑ i ∈ s,w i*spherical_zonal_term r j (z i)=0) :
    Law d k s w z := by
  have hd : 3 ≤ d := by omega
  have hd' : 2 ≤ d := by omega
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b c e hab hce
    cases k with
    | zero => simp [(spherical_zonal_term_one d 0 hd').2,h1]
    | succ k =>
      have h := ih k (by omega) (fun j hj jk => hu j hj (by omega))
      have l := ih (k-1) (by omega) (fun j hj jk => hu j hj (by omega))
      have q := identity d r k hd' hr de s w z hu a b c e hab hce
      dsimp only at q
      have u := turn d k s w z h c e a b hce hab
      rw [mul_comm c a,mul_comm e b] at u
      rw [turn d k s w z h a b c e hab hce,u,h a b c e hab hce,l a b c e hab hce,
        (op4040_zonal_lowering d hd' k a).1,(op4040_zonal_lowering d hd' k c).1] at q
      have dk : (0:ℝ)<k+d-2 := by
        have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
        linarith [Nat.cast_nonneg (α:=ℝ) k]
      apply mul_left_cancel₀ (pow_ne_zero 2 dk.ne')
      let P := spherical_zonal_term d k
      let Q := spherical_zonal_term d (k-1)
      let t (i) := a*c+b*e*z i
      have v :
          ((k:ℝ)+d-2)*(∑ i ∈ s,w i*spherical_zonal_term d (k+1) (t i)) =
          (2*(k:ℝ)+d-2)*(∑ i ∈ s,w i*(t i*P (t i))) -
            (k:ℝ)*(Q a*Q c) := by
        unfold Q
        rw [← l a b c e hab hce,mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        unfold t P
        linear_combination w i*recZ d k hd (a*c+b*e*z i)
      rw [sq,mul_assoc _ _ (∑ _ ∈ _,_),v,show
        ((k:ℝ)+d-2)*((k:ℝ)+d-2)*(spherical_zonal_term d (k+1) a*spherical_zonal_term d (k+1) c) =
        (((k:ℝ)+d-2)*spherical_zonal_term d (k+1) a)*(((k:ℝ)+d-2)*spherical_zonal_term d (k+1) c)
        by ring,recZ d k hd a,recZ d k hd c]
      unfold P Q t
      linear_combination (2*(k:ℝ)+d-2)*q

end DesignTranslate

open Finset DesignTranslate
set_option maxHeartbeats 2200000

theorem spherical_zonal_translation_nonnegative (d m : ℕ) (hd : 3 ≤ d) (f : ℕ → ℝ)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ ∑ k ∈ range (m+1), f k*(spherical_zonal_term d k x*spherical_zonal_term d k y) := by
  let r := d-1
  have hr : 2 ≤ r := by unfold r;omega
  obtain ⟨g,g0,gt,gn,best⟩ := op4040_fixed_cutoff_optimum r m m hr
  obtain ⟨ι,s,w,z,hw,h1,hu,_⟩ := op4040_contact_quadrature r m m hr g g0 gt gn best
  let b := Real.sqrt (1-x^2)
  let e := Real.sqrt (1-y^2)
  have hxb : x^2+b^2=1 := by
    have u := abs_le.mp hx
    rw [show b^2=1-x^2 by exact Real.sq_sqrt (by nlinarith [u.1,u.2])];ring
  have hye : y^2+e^2=1 := by
    have u := abs_le.mp hy
    rw [show e^2=1-y^2 by exact Real.sq_sqrt (by nlinarith [u.1,u.2])];ring
  calc
    0 ≤ ∑ i ∈ s,w i*spherical_zonal_series d m f (x*y+b*e*z i) := by
      refine sum_nonneg fun i hi => mul_nonneg (hw i hi).1 (hF _ ?_)
      have t := abs_le.mp (hw i hi).2.1
      have a : 0 ≤ b*e := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      apply abs_le.mpr
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left t.1 a,hxb,hye,sq_nonneg (x+y),sq_nonneg (b-e)]
      nlinarith only [mul_le_mul_of_nonneg_left t.2 a,hxb,hye,sq_nonneg (x-y),sq_nonneg (b-e)]
    _ = _ := by
      simp only [spherical_zonal_series_eq_sum_term,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      have km : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [←law d r k hr (by unfold r;omega) s w z h1
        (fun j hj jk => (hu j hj (jk.trans km)).2 (.inl (jk.trans km))) x b y e hxb hye,mul_sum]
      exact sum_congr rfl fun i _ => by ring
