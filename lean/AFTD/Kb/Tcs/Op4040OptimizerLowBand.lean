import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040OptimizerFirstLower
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.Op4040ZonalZeroMean

/-!
# op4040_optimizer_low_band

Topic: combinatorics   Node: 49c35f9f1a78

Provenance: original. Related work: OP-4040, IN-2573. The ordinary design LP in arXiv:2612.00830, for the unequal-radius extension of arXiv:2612.17520. Uses the contact quadrature and angular resolvent argument of op4040_third_sign_large_order. Computations 73799 and 73831.

Let d≥2 and m≥p≥2 be integers. At fixed d,p,m suppose F is a spherical zonal series through degree m with coefficients f(k) in dimension d and maximizes the value at one among those with f(0)=1, f(k)≤0 for p<k≤m and nonnegative values throughout [−1,1]. Write A=3p²+3(d−1)p+(d−1)². For every integer j with 0≤j≤m satisfying (j(j+d−2)−(d−1)) A ≤ p³, its coefficient f(j) is nonnegative.
-/

open Finset ZonalShift
namespace DesignMass
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600

def Rep (d : ℕ) (F : ℝ → ℝ) (c : ℝ) :=
  ∃ (m : ℕ) (f : ℕ → ℝ), f 0 = c ∧ ∀ z, spherical_zonal_series d m f z = F z

lemma extend (d n m : ℕ) (h : n ≤ m) (f : ℕ → ℝ) (z : ℝ) :
    spherical_zonal_series d m (fun i => if i ≤ n then f i else 0) z =
    spherical_zonal_series d n f z := by
  simp only [spherical_zonal_series_eq_sum_term]
  rw [← sum_subset (range_mono (Nat.succ_le_succ h))
      (f:=fun i => (if i ≤ n then f i else 0)*spherical_zonal_term d i z)
      (fun i _ hh => by simp only [mem_range] at hh; rw [if_neg (by omega),zero_mul])]
  exact sum_congr rfl fun i hi => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma add (d : ℕ) {F G : ℝ → ℝ} {x y : ℝ} (hf : Rep d F x) (hg : Rep d G y) (a b : ℝ) :
    Rep d (fun z => a*F z + b*G z) (a*x + b*y) := by
  obtain ⟨m,f,hf,ef⟩ := hf
  obtain ⟨n,g,hg,eg⟩ := hg
  refine ⟨m+n,fun k => a*(if k ≤ m then f k else 0) + b*(if k ≤ n then g k else 0),
    by simp [hf,hg],?_⟩
  intro z
  dsimp only
  rw [←ef,←eg,← extend d m (m+n) (by omega) f,← extend d n (m+n) (by omega) g]
  simp only [spherical_zonal_series_eq_sum_term,add_mul,sum_add_distrib,mul_sum,mul_assoc]

lemma positive (d : ℕ) (hd : 2 ≤ d) {F : ℝ → ℝ} {x : ℝ} (hf : Rep d F x)
    (h : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ F z) : 0 ≤ x := by
  obtain ⟨m,f,fx,ef⟩ := hf
  by_contra! neg
  let g := fun k => if k=0 then 0 else f k
  have val (z : ℝ) : F z = x + spherical_zonal_series d m g z := by
    rw [←ef,spherical_zonal_series_eq_sum_term,spherical_zonal_series_eq_sum_term,
      sum_range_succ',sum_range_succ']
    simp [fx,g,(spherical_zonal_term_one d 0 hd).2,add_comm]
  have hg := op4040_zonal_zero_mean d m hd g (by simp [g])
    (fun z hz => by linarith only [val z,h z hz,neg])
  have eq : spherical_zonal_series d m g 0=0 := by
    rw [spherical_zonal_series_eq_sum_term]
    exact sum_eq_zero fun k hk => by rw [hg k (Nat.le_of_lt_succ (mem_range.mp hk)),zero_mul]
  linarith only [val 0,h 0 (by norm_num),eq,neg]

noncomputable def scale (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => scale d j*(1-up d (j+1))/up d j

lemma step (d j : ℕ) (hd : 2 ≤ d) :
    scale d (j+1)*up d j = scale d j*(1-up d (j+1)) := by
  rw [scale,div_mul_cancel₀ _ (ups d j hd).1.ne']

lemma positiveScale (d : ℕ) (hd : 2 ≤ d) (j : ℕ) : 0 < scale d j := by
  induction j with
  | zero => rw [scale]; norm_num
  | succ j ih =>
    rw [scale]
    refine div_pos (mul_pos ih (sub_pos.mpr ?_)) (ups d j hd).1
    rw [up,if_neg (by omega : j+1 ≠ 0)]
    have hr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    have hj : 0 < ((j+1:ℕ):ℝ) := by positivity
    rw [div_lt_one (by linarith)]
    linarith

lemma mulx (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ) (hf : ∀ k, m < k → f k = 0) :
    ∃ g : ℕ → ℝ, (∀ j, m+1 < j → g j=0) ∧
    (∀ j, scale d j*g j = up d j*(scale d (j+1)*f (j+1)) +
      (1-up d j)*(scale d (j-1)*f (j-1))) ∧
    ∀ z, spherical_zonal_series d (m+1) g z = z*spherical_zonal_series d m f z := by
  refine ⟨fun j => ZonalShift.lift d f j - f j,?_,?_,?_⟩
  · intro j hj
    simp [ZonalShift.lift,hf _ (show m<j by omega),hf _ (show m<j-1 by omega),
      hf _ (show m<j+1 by omega)]
  · intro j
    have b := step d j hd
    cases j with
    | zero =>
      simp [ZonalShift.lift,show up d 0=1 by simp [up]] at b ⊢
      linear_combination -f 1 * b
    | succ j =>
      simp only [ZonalShift.lift,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
      linear_combination f j * step d j hd - f (j+1+1)*b
  intro z
  have e := ZonalShift.twice d m hd f hf z
  simp only [spherical_zonal_series_eq_sum_term,sub_mul,sum_sub_distrib] at e ⊢
  rw [e,sum_range_succ (n:=m+1) (f:=fun i => f i*spherical_zonal_term d i z),
    hf (m+1) (by omega),zero_mul]
  ring
end DesignMass

open Finset ZonalShift
namespace DesignMass
set_option maxHeartbeats 1800000

lemma product (d j : ℕ) (hd : 2 ≤ d) (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, m < k → f k = 0) :
    Rep d (fun z => spherical_zonal_term d j z*spherical_zonal_series d m f z) (scale d j*f j) := by
  induction j using Nat.strong_induction_on generalizing m f with
  | h j ih =>
    cases j with
    | zero =>
      exact ⟨m,f,by simp [scale],fun z => by simp [(spherical_zonal_term_one d 0 hd).2]⟩
    | succ j =>
      obtain ⟨g,hg,hg1,hg2⟩ := mulx d m hd f hf
      have hu := (ups d j hd).1.ne'
      have h := add d (ih j (by omega) _ g hg) (ih (j-1) (by omega) _ f hf)
        (1/up d j) (-(1-up d j)/up d j)
      rw [hg1,show 1/up d j * (up d j * (scale d (j+1)*f (j+1))+
        (1-up d j)*(scale d (j-1)*f (j-1))) +
        -(1-up d j)/up d j * (scale d (j-1)*f (j-1)) = scale d (j+1)*f (j+1) by
          field_simp;ring] at h
      convert h using 1
      funext z
      rw [hg2]
      field_simp
      linear_combination -spherical_zonal_series d m f z * mulZ d j hd z

lemma energy (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz : |z| ≤ 1) (j : ℕ) :
    (1-z^2)*(spherical_zonal_term d j z)^2 +
      (spherical_zonal_term d (j-1) z - z*spherical_zonal_term d j z)^2 ≤ 1-z^2 ∨ j=0 := by
  cases j with
  | zero => exact .inr rfl
  | succ j =>
    left
    induction j with
    | zero =>
      have hz1 := mulZ d 0 hd z
      simp [up,(spherical_zonal_term_one d 0 hd).2] at hz1
      simp only [Nat.zero_add,Nat.add_sub_cancel,(spherical_zonal_term_one d 0 hd).2,← hz1]
      apply le_of_eq
      ring
    | succ j ih =>
      let k := j+1
      have hq : 0 ≤ 1-up d k := sub_nonneg.mpr (ups d k hd).2
      have he : 1-up d k ≤ up d k := by
        rw [up,if_neg (by omega : k ≠ 0)]
        have dp : 2 ≤ (d:ℝ) := by exact_mod_cast hd
        have kp : 0 < (k:ℝ) := by unfold k; positivity
        have den : 0 < 2*(k:ℝ)+d-2 := by linarith
        have hv := (le_div_iff₀ den).mpr (show 1/2 * (2*(k:ℝ)+d-2) ≤ (k:ℝ)+d-2 by linarith)
        linarith only [hv]
      have eq : up d k * (spherical_zonal_term d (k+1) z - z*spherical_zonal_term d k z) =
          -(1-up d k) * (spherical_zonal_term d (k-1) z - z*spherical_zonal_term d k z) := by
        linear_combination -mulZ d k hd z
      have e : |spherical_zonal_term d (k+1) z - z*spherical_zonal_term d k z| ≤
          |spherical_zonal_term d (k-1) z - z*spherical_zonal_term d k z| := by
        apply le_of_mul_le_mul_left _ (ups d k hd).1
        have v := congrArg abs eq
        rw [abs_mul,abs_of_pos (ups d k hd).1,abs_mul,abs_neg,abs_of_nonneg hq] at v
        rw [v]
        exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
      have v := sq_le_sq.mpr e
      rw [Nat.add_sub_cancel]
      change (1-z^2)*spherical_zonal_term d k z ^2+
        (spherical_zonal_term d (k-1) z-z*spherical_zonal_term d k z)^2 ≤ 1-z^2 at ih
      change (1-z^2)*spherical_zonal_term d (k+1) z ^2+
        (spherical_zonal_term d k z-z*spherical_zonal_term d (k+1) z)^2 ≤ 1-z^2
      linarith only [v,ih]

lemma atMostOne (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz : |z| ≤ 1) (j : ℕ) :
    spherical_zonal_term d j z ≤ 1 := by
  rcases hz.eq_or_lt with h|h
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h
    · rw [h,(spherical_zonal_term_one d j hd).1]
    rw [h,parity d j hd 1,(spherical_zonal_term_one d j hd).1]
    split <;> norm_num
  rcases energy d hd z hz j with v|e
  · have hx : 0 < 1-z^2 := by nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
    have m : (spherical_zonal_term d j z)^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ hx
      linarith only [v,sq_nonneg (spherical_zonal_term d (j-1) z-z*spherical_zonal_term d j z)]
    nlinarith
  rw [e,(spherical_zonal_term_one d j hd).2]
end DesignMass

open Finset ZonalShift
namespace DesignMass
set_option maxHeartbeats 2200000
lemma diff (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz : |z| ≤ 1) (k : ℕ) :
    ((d:ℝ)-1)*(spherical_zonal_term d k z-spherical_zonal_term d (k+1) z) ≤
      (2*(k:ℝ)+d-1)*(1-z) := by
  induction k with
  | zero =>
    have e := mulZ d 0 hd z
    simp [up,(spherical_zonal_term_one d 0 hd).2] at e
    simp [(spherical_zonal_term_one d 0 hd).2,← e]
  | succ k ih =>
    have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    have f := (op4040_zonal_lowering d hd (k+1) z).2
    rw [Nat.add_sub_cancel] at f
    push_cast at f ⊢
    have kr : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have e : 0 < 2*((k:ℝ)+1)+d-2 := by linarith
    have v := mul_le_mul_of_nonneg_left (atMostOne d hd z hz (k+1))
      (show 0 ≤ ((d:ℝ)-1)*(2*((k:ℝ)+1)+d-2)*(1-z) from
        mul_nonneg (mul_nonneg (by linarith) e.le) (sub_nonneg.mpr (abs_le.mp hz).2))
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1+d-2 by linarith)
    linarith only [mul_le_mul_of_nonneg_left ih (show 0 ≤ (k:ℝ)+1 by linarith),v,
      congrArg (fun x : ℝ => ((d:ℝ)-1)*x) f]

lemma tangent (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz : |z| ≤ 1) (j : ℕ) :
    ((d:ℝ)-1)*(1-spherical_zonal_term d j z) ≤ (j:ℝ)*(j+d-2)*(1-z) := by
  induction j with
  | zero => simp [(spherical_zonal_term_one d 0 hd).2]
  | succ j ih =>
    push_cast
    linarith only [ih,diff d hd z hz j]

lemma first (d : ℕ) (hd : 2 ≤ d) : scale d 1 = 1/(d:ℝ) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [scale,scale,up,up,if_pos rfl,if_neg (by decide : (1:ℕ) ≠ 0)]
  push_cast
  rw [show 2*1+(d:ℝ)-2=d by ring]
  field_simp
  ring

lemma compare (d m j : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (hj : j ≤ m)
    (f : ℕ → ℝ) (hf : f 0=1)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) :
    (d:ℝ)-1-(j:ℝ)*(j+d-2)*(1-f 1/d) ≤ ((d:ℝ)-1)*(scale d j*f j) := by
  let b (i : ℕ) := if i ≤ m then f i else 0
  have hb : ∀ i, m < i → b i=0 := fun i hi => if_neg (not_le.mpr hi)
  let F := spherical_zonal_series d m f
  let L := (j:ℝ)*(j+d-2)
  have r : Rep d F 1 := ⟨m,f,hf,fun _ => rfl⟩
  have rs (k : ℕ) (hk : k ≤ m) :
      Rep d (fun z => spherical_zonal_term d k z*F z) (scale d k*f k) := by
    have h := product d k hd m b hb
    have e : spherical_zonal_series d m b=F := funext (extend d m m le_rfl f)
    rw [e,show b k=f k by exact if_pos hk] at h
    exact h
  have rt : Rep d (fun z => z*F z) (f 1/d) := by
    have e : ∀ z, spherical_zonal_term d 1 z = z := by
      intro z
      have h := mulZ d 0 hd z
      simpa [up,(spherical_zonal_term_one d 0 hd).2] using h.symm
    have h := rs 1 hm
    simp_rw [e,first d hd,one_div,inv_mul_eq_div] at h
    exact h
  have h := add d (rs j hj) (add d r rt (L-((d:ℝ)-1)) (-L)) ((d:ℝ)-1) 1
  have t := positive d hd h (fun z hz => by
    have hv := mul_le_mul_of_nonneg_right (tangent d hd z hz j) (show 0 ≤ F z from hF z hz)
    unfold L
    linarith only [hv])
  unfold L at t
  linarith only [t]
end DesignMass

theorem op4040_optimizer_low_band (d p m : ℕ) (hd : 2 ≤ d) (hp : 2 ≤ p) (hm : p ≤ m)
    (f : ℕ → ℝ) (hf : f 0 = 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : ∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
      (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
      spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1)
    (j : ℕ) (hj : j ≤ m)
    (h : ((j:ℝ)*(j+d-2)-(d-1))*(3*(p:ℝ)^2+3*(d-1)*p+((d:ℝ)-1)^2) ≤ (p:ℝ)^3) :
    0 ≤ f j := by
  have lb := op4040_optimizer_first_lower d p m hd hp hm f hf ht hF best
  have cmp := DesignMass.compare d m j hd (by omega) hj f hf hF
  have dp : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have pp : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have jp : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have d0 : 0 < (d:ℝ) := by linarith
  have p0 : 0 < (p:ℝ) := by linarith
  have d1 : 0 < (d:ℝ)-1 := by linarith
  let L := (j:ℝ)*(j+d-2)
  let A := 3*(p:ℝ)^2+3*(d-1)*p+((d:ℝ)-1)^2
  let P := (p:ℝ)^3+(d-1)*A
  have hl : 0 ≤ L := mul_nonneg jp (by linarith)
  have ha : 0 < A := by unfold A; positivity
  have hp' : 0 < P := by unfold P; positivity
  have hn : L*A ≤ P := by unfold L P A; linarith only [h]
  have h1 : (d:ℝ)*p^3 ≤ P*f 1 := lb
  have he : 0 ≤ (d:ℝ)-1-L*(1-f 1/d) := by
    apply le_of_mul_le_mul_left _ d0
    rw [mul_zero,mul_sub,mul_left_comm _ L,mul_sub _ 1 _,mul_one,mul_div_cancel₀ _ d0.ne']
    apply le_of_mul_le_mul_left _ hp'
    have v := mul_le_mul_of_nonneg_left h1 hl
    have w := mul_le_mul_of_nonneg_left hn (mul_nonneg d0.le d1.le)
    dsimp only [P] at v w ⊢
    linarith only [v,w]
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (he.trans cmp) d1)
    (DesignMass.positiveScale d hd j)
