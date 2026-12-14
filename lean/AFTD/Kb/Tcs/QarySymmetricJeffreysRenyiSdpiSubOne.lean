import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysRenyiSdpi
import AFTD.Kb.Tcs.QarySymmetricCriticalDivergenceBound
import AFTD.Kb.Tcs.QarySymmetricSdpiLowerOfBounded
import AFTD.Kb.Tcs.JeffreysRenyiDiv
import AFTD.Kb.Tcs.RenyiDiv
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Tcs.JeffreysCriticalPathContraction
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Tcs.QarySymmetricChannelApply
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Tcs.JeffreysRenyiAdmissible
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.F

/-!
# qary_symmetric_jeffreys_renyi_sdpi_sub_one

Topic: information   Node: 9922caa990af

Provenance: formalization of a published result. Source: arXiv:2612.13851 Theorem 3(a)

For every natural number q ≥ 3, real transition probabilities v > 0 and u > 0 with u ≠ v and v + (q - 1 : ℝ) * u = 1, and order ρ such that 0 < ρ and ρ < 1, the Jeffreys-Rényi SDPI coefficient satisfies jeffreys_renyi_sdpi q v u ρ = (v - u)^2 / (v + u).
-/

namespace LowOrder
noncomputable section
open Real Set
set_option maxHeartbeats 2200000

def factor (a x : ℝ) := 1+x*a
def frac (a x : ℝ) := a/factor a x
def prod (p q a b x : ℝ) := (factor a x)^p * (factor b x)^q
def rate (p q a b x : ℝ) := p*frac a x+q*frac b x
def slope (p q a b x : ℝ) := prod p q a b x * rate p q a b x

lemma positive {a t : ℝ} (ha : -1 ≤ a) (tl : 0 ≤ t) (tu : t < 1) :
    0 < factor a t := by unfold factor; nlinarith

lemma df (a t : ℝ) : HasDerivAt (factor a) a t := by
  convert (((hasDerivAt_id' t).mul_const a).const_add 1) using 1 <;> first | rfl | simp

lemma dfPow (p : ℝ) {a t : ℝ} (ha : 0 < factor a t) :
    HasDerivAt (fun x => factor a x ^ p) (factor a t ^ p * (p * frac a t)) t := by
  convert (df a t).rpow_const (p:=p) (Or.inl ha.ne') using 1 <;> try rfl
  unfold frac
  rw [Real.rpow_sub ha,Real.rpow_one]
  ring

lemma dProd (p q : ℝ) {a b t : ℝ} (ha : 0 < factor a t) (hb : 0 < factor b t) :
    HasDerivAt (prod p q a b) (slope p q a b t) t := by
  convert (dfPow p ha).mul (dfPow q hb) using 1 <;> try rfl
  unfold slope prod rate
  ring

lemma dFrac {a t : ℝ} (ha : 0 < factor a t) :
    HasDerivAt (frac a) (-(frac a t)^2) t := by
  convert (hasDerivAt_const t a).div (df a t) ha.ne' using 1 <;> try rfl
  unfold frac; ring

lemma dSlope (p q : ℝ) {a b t : ℝ} (ha : 0 < factor a t) (hb : 0 < factor b t) :
    HasDerivAt (slope p q a b) (prod p q a b t *
      ((rate p q a b t)^2-p*(frac a t)^2-q*(frac b t)^2)) t := by
  have d := ((dFrac ha).const_mul p).add ((dFrac hb).const_mul q)
  convert (dProd p q ha hb).mul d using 1 <;> try rfl
  simp only [Pi.add_apply,slope,rate]
  ring

lemma slope_mono {p q a b x y : ℝ} (hp : p ≤ 0) (hq : q ≤ 0) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1) (hxy : x ≤ y)
    (au : a ≤ 1) (bu : b ≤ 1) : slope p q a b x ≤ slope p q a b y := by
  apply ErasedBinary.growth hxy
  intro t ht
  have pos (v : ℝ) (l : -1 ≤ v) (u : v ≤ 1) : 0 < factor v t := by
    rcases le_total 0 t with h|h
    · exact positive l h (ht.2.trans_lt hy.2)
    unfold factor
    nlinarith [hx.1.trans_le ht.1]
  have pa := pos a ha au
  have pb := pos b hb bu
  refine ⟨_,dSlope p q pa pb, mul_nonneg ?_ ?_⟩
  · unfold prod; positivity
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg _)).trans
    (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)).trans (sq_nonneg _))))

def curve (p a b x : ℝ) := (prod p (1-p) a b x+prod p (1-p) a b (-x))/2
def velocity (p a b x : ℝ) := (slope p (1-p) a b x-slope p (1-p) a b (-x))/2
def total (p a b x : ℝ) := (prod (p-2) (-1-p) a b x + prod (p-2) (-1-p) a b (-x))/2

lemma total_mon {p a b x y : ℝ} (hp : 0 < p) (hu : p < 1)
    (al : -1 ≤ a) (au : a ≤ 1) (bl : -1 ≤ b) (bu : b ≤ 1)
    (xl : 0 ≤ x) (xy : x ≤ y) (yu : y < 1) :
    total p a b x ≤ total p a b y := by
  apply ErasedBinary.growth xy
  intro t ht
  have tl := xl.trans ht.1
  have tu := ht.2.trans_lt yu
  have g (v : ℝ) (l : -1 ≤ v) (u : v ≤ 1) : 0 < factor v (-t) := by
    unfold factor; nlinarith
  have f := dProd (p-2) (-1-p) (positive al tl tu) (positive bl tl tu)
  have d := dProd (p-2) (-1-p) (g a al au) (g b bl bu)
  refine ⟨_,(f.add (d.comp t (hasDerivAt_id' t).neg)).div_const 2,?_⟩
  have u := slope_mono (p:=p-2) (q:=-1-p) (by linarith) (by linarith) al bl
    (x:=-t) (y:=t) ⟨by linarith,by linarith⟩ ⟨by linarith,tu⟩ (by linarith) au bu
  linarith only [u]

lemma lowDD (p : ℝ) {a b t : ℝ} (ha : 0 < factor a t) (hb : 0 < factor b t) :
    HasDerivAt (slope p (1-p) a b)
      (p*(p-1)*(a-b)^2*prod (p-2) (-1-p) a b t) t := by
  convert dSlope p (1-p) ha hb using 1 <;> try rfl
  unfold prod rate frac
  rw [show -1-p=1-p-2 by ring,Real.rpow_sub ha,Real.rpow_sub hb,
    Real.rpow_two,Real.rpow_two]
  have z : a*factor b t-b*factor a t=a-b := by unfold factor; ring
  rw [← z]
  field_simp
  <;> ring

lemma derivs {p a b t : ℝ} (al : -1 ≤ a) (au : a ≤ 1) (bl : -1 ≤ b) (bu : b ≤ 1)
    (tl : 0 ≤ t) (tu : t < 1) :
    HasDerivAt (curve p a b) (velocity p a b t) t ∧
    HasDerivAt (velocity p a b) (p*(p-1)*(a-b)^2*total p a b t) t := by
  have x := positive al tl tu
  have y := positive bl tl tu
  have x' : 0 < factor a (-t) := by unfold factor; nlinarith
  have y' : 0 < factor b (-t) := by unfold factor; nlinarith
  have n := (hasDerivAt_id' t).neg
  constructor
  · convert ((dProd p (1-p) x y).add ((dProd p (1-p) x' y').comp t n)).div_const 2 using 1 <;> try rfl
    unfold velocity; ring
  convert ((lowDD p x y).sub ((lowDD p x' y').comp t n)).div_const 2 using 1 <;> try rfl
  unfold total; ring

end
end LowOrder

namespace LowOrder
noncomputable section
open Real Set PowerLift
set_option maxHeartbeats 1800000

lemma curve_bound {p a b r : ℝ} (hp : 0 < p) (hu : p < 1)
    (al : -1 ≤ a) (au : a ≤ 1) (bl : -1 ≤ b) (bu : b ≤ 1)
    (rl : 0 ≤ r) (ru : r ≤ 1) :
    1-r^2+r^2*curve p a b 1 ≤ curve p a b r := by
  have vel (t : ℝ) (tl : 0 ≤ t) (tu : t < 1) :
      0 ≤ velocity p a b (r*t)*r-r^2*velocity p a b t := by
    let f := fun x => velocity p a b (r*x)*r-r^2*velocity p a b x
    have g : f 0 ≤ f t := by
      apply ErasedBinary.growth tl
      intro x hx
      have z := hx.1
      have u := hx.2.trans_lt tu
      have e := mul_nonneg rl z
      have v := mul_le_of_le_one_left z ru
      have d := (derivs (p:=p) al au bl bu z u).2
      have d' := (derivs (p:=p) al au bl bu e (v.trans_lt u)).2
      refine ⟨_, ((d'.comp x ((hasDerivAt_id' x).const_mul r)).mul_const r).sub
        (d.const_mul (r^2)),?_⟩
      have j := total_mon hp hu al au bl bu e v u
      have c : p*(p-1)*(a-b)^2*r^2 ≤ 0 := by
        have k := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hu.le)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg k (sq_nonneg _)) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonpos_left j c]
    rwa [show f 0=0 by simp [f,velocity]] at g
  let F := fun t => curve p a b (r*t)-r^2*curve p a b t
  have cont : Continuous (curve p a b) := by
    have hb : 0 < 1-p := by linarith
    unfold curve prod factor
    fun_prop (disch:=first | exact hp.le | exact hb.le | positivity)
  have mon : MonotoneOn F (Icc 0 1) := by
    have d (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) :
        HasDerivAt F (velocity p a b (r*t)*r-r^2*velocity p a b t) t := by
      rw [interior_Icc] at ht
      have n := ht.1.le
      have l := mul_nonneg rl n
      have u := (mul_le_of_le_one_left n ru).trans_lt ht.2
      have d := (derivs (p:=p) al au bl bu n ht.2).1
      have d' := (derivs (p:=p) al au bl bu l u).1
      convert (d'.comp t ((hasDerivAt_id' t).const_mul r)).sub (d.const_mul (r^2)) using 1 <;> first | rfl | ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · unfold F; exact ((cont.comp (continuous_const.mul continuous_id')).sub
        (continuous_const.mul cont)).continuousOn
    · exact fun t ht => (d t ht).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(d t ht).deriv]
    rw [interior_Icc] at ht
    exact vel t ht.1.le ht.2
  have k := mon (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have z : curve p a b 0=1 := by simp [curve,prod,factor]
  simp only [F,mul_zero,mul_one,z] at k
  linarith only [k]

lemma curve_eq {a b : ℝ} (p : ℝ) (al : -1 ≤ a) (au : a ≤ 1) (bl : -1 ≤ b) (bu : b ≤ 1)
    {r : ℝ} (rl : 0 ≤ r) (ru : r ≤ 1) :
    curve p a b r = T p ((1+r*a)/2) ((1+r*b)/2) + T p ((1-r*a)/2) ((1-r*b)/2) := by
  have f (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : T p (x/2) (y/2) = T p x y /2 := by
    have g := same p (show (0:ℝ)<2 by norm_num)
    unfold T at *
    rw [Real.div_rpow hx (by norm_num),Real.div_rpow hy (by norm_num),div_mul_div_comm,g]
  rw [f _ _ (by nlinarith) (by nlinarith),f _ _ (by nlinarith) (by nlinarith)]
  simp only [curve,prod,factor,T,neg_mul,← sub_eq_add_neg,add_div]

end
end LowOrder

namespace LowOrder
noncomputable section
open Real Set PowerLift
set_option maxHeartbeats 2200000
lemma tscale (p : ℝ) {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T p (a*x) (b*y) = T p a b*T p x y := by
  unfold T; rw [Real.mul_rpow ha hx, Real.mul_rpow hb hy]; ring

lemma upperT {p a b : ℝ} (hp : 0 < p) (hu : p < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    T p a b ≤ p*a+(1-p)*b := by
  have h := sub_pos.mpr hu
  rcases ha.eq_or_lt with e|r
  · rw [← e,T,zero_rpow hp.ne',zero_mul]
    positivity
  rcases hb.eq_or_lt with e|t
  · rw [← e,T,zero_rpow h.ne',mul_zero]
    positivity
  exact conc hp.le hu.le r t

lemma pair_bound {q : ℕ} {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    {p : ℝ} (hp : 0 < p) (pu : p < 1) {i j : Fin q} (ij : i ≠ j)
    {a b d e : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pd : 0 ≤ d) (pe : 0 ≤ e)
    (ab : a+b=1) (de : d+e=1) :
    let c := (v-u)^2/(v+u)
    1-c+c*(T p a d + T p b e) ≤
      S p (mix (channel v u) i j a b) (mix (channel v u) i j d e) := by
  let s := a-b
  let t := d-e
  let r := (v-u)/(v+u)
  have h := add_pos hv hu
  have l : -1 ≤ s := by unfold s; linarith
  have k : s ≤ 1 := by unfold s; linarith
  have l' : -1 ≤ t := by unfold t; linarith
  have k' : t ≤ 1 := by unfold t; linarith
  have rl := abs_nonneg r
  have ru : |r| ≤ 1 := by
    unfold r; rw [abs_div,abs_of_pos h]
    exact (div_le_one h).mpr (abs_le.mpr ⟨by linarith,by linarith⟩)
  have bound := curve_bound hp pu l k l' k' rl ru
  rw [curve_eq p l k l' k' zero_le_one le_rfl,curve_eq p l k l' k' rl ru,
    one_mul,one_mul,show (1+s)/2=a by unfold s; linarith,show (1-s)/2=b by unfold s; linarith,
    show (1+t)/2=d by unfold t; linarith,show (1-t)/2=e by unfold t; linarith,sq_abs] at bound
  have z : 1-r^2+r^2*(T p a d+T p b e) ≤
      T p ((1+r*s)/2) ((1+r*t)/2)+T p ((1-r*s)/2) ((1-r*t)/2) := by
    rcases le_total 0 r with n|n
    · rwa [abs_of_nonneg n] at bound
    rw [abs_of_nonpos n,neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg,sub_neg_eq_add,sub_neg_eq_add,
      add_comm (T p ((1-r*s)/2) _)] at bound
    exact bound
  have g := bias h ab
  have f := bias h de
  have y (x : ℝ) (xl : -1 ≤ x) (xu : x ≤ 1) :
      0 ≤ (1+r*x)/2 ∧ 0 ≤ (1-r*x)/2 := by
    have m := abs_le.mp ru
    have q : |r*x| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul ru (abs_le.mpr ⟨xl,xu⟩) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have ⟨j,w⟩ := abs_le.mp q
    constructor <;> linarith
  dsimp only
  rw [pairS p hu hs i j ij a b d e ab de,g.1,g.2,f.1,f.2,
    tscale p h.le h.le (y s l k).1 (y t l' k').1,tscale p h.le h.le (y s l k).2 (y t l' k').2,
    same p h,show (v-u)^2/(v+u)=(v+u)*r^2 by unfold r; field_simp]
  change _ ≤ 1-(v+u)+((v+u)*T p ((1+r*s)/2) ((1+r*t)/2) + (v+u)*T p ((1-r*s)/2) ((1-r*t)/2))
  linarith only [mul_le_mul_of_nonneg_left z h.le]

end
end LowOrder

namespace LowOrder
noncomputable section
open Real Finset PowerLift
set_option maxHeartbeats 2200000

lemma balance {α : Type} (s : Finset α) (ns : s.Nonempty)
    (f g : α → ℝ) (hf : ∑ i ∈ s, f i = 0)
    (rule : ∀ i ∈ s, ∀ j ∈ s, ∀ a b : ℝ, 0 < a → 0 < b → a*f i+b*f j=0 →
      0 ≤ a*g i+b*g j) : 0 ≤ ∑ i ∈ s, g i := by
  by_contra! h
  have n : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ns
  let m := (∑ i ∈ s, g i) / (s.card:ℝ)
  have mp : m < 0 := div_neg_of_neg_of_pos h n
  have z : ∑ i ∈ s, (m-g i) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold m; rw [mul_div_cancel₀ _ n.ne',sub_self]
  obtain ⟨i,hi,j,hj,a,b,ha,hb,u,v⟩ := two_point_balance_of_zero_sums s ns f _ hf z
  linarith only [v,rule i hi j hj a b ha hb u,mul_neg_of_pos_of_neg (add_pos ha hb) mp]

lemma tangent {p x y a b : ℝ} (hp : 0 < p) (hu : p < 1) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) : T p a b ≤ L p x y a b := by
  rw [L,mul_comm,← div_le_iff₀ (pos p hx hy),← rel p hx hy ha hb]
  exact conc hp.le hu.le (div_pos ha hx) (div_pos hb hy)

variable {q : ℕ}

lemma pair_all {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    {p : ℝ} (hp : 0 < p) (pu : p < 1) (i j : Fin q)
    {a b d e : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pd : 0 ≤ d) (pe : 0 ≤ e)
    (ab : a+b=1) (de : d+e=1) :
    let c := (v-u)^2/(v+u)
    1-c+c*(T p a d + T p b e) ≤
      S p (mix (channel v u) i j a b) (mix (channel v u) i j d e) := by
  by_cases ij : i=j
  · subst j
    have m (x y : ℝ) (xy : x+y=1) : mix (channel v u) i i x y = channel v u i := by
      funext k; rw [mix,← add_mul,xy,one_mul]
    have z := diagonal hv hu hs p i i (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [m _ _ (by norm_num)] at z
    dsimp only
    rw [m _ _ ab,m _ _ de,z]
    have k : T p a d + T p b e ≤ 1 := by
      linarith only [upperT hp pu pa pd,upperT hp pu pb pe,
        congrArg (fun x => p*x) ab,congrArg (fun x => (1-p)*x) de]
    linarith only [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (v-u)^2/(v+u))]
  exact pair_bound hv hu hs hp pu ij pa pb pd pe ab de

lemma pair_raw {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    {p : ℝ} (hp : 0 < p) (pu : p < 1) (i j : Fin q)
    {a b d e : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pd : 0 ≤ d) (pe : 0 ≤ e)
    (ab : 0 < a+b) (de : a+b=d+e) :
    let c := (v-u)^2/(v+u)
    (1-c)*(a+b)+c*(T p a d+T p b e) ≤
      S p (mix (channel v u) i j a b) (mix (channel v u) i j d e) := by
  let t := a+b
  have ht : 0 < t := ab
  have m := pair_all hv hu hs hp pu i j (div_nonneg pa ht.le) (div_nonneg pb ht.le)
    (div_nonneg pd ht.le) (div_nonneg pe ht.le)
    (by rw [← add_div]; exact div_self ht.ne') (by rw [← add_div,← de]; exact div_self ht.ne')
  have g (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : t*T p (x/t) (y/t) = T p x y := by
    have f := tscale p ht.le ht.le (div_nonneg hx ht.le) (div_nonneg hy ht.le)
    rwa [mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',same p ht,eq_comm] at f
  have z := mul_le_mul_of_nonneg_left m ht.le
  dsimp only at z ⊢
  rw [mul_add,mul_left_comm t _ (T _ _ _ + _),mul_add t (T _ _ _),g a d pa pd,g b e pb pe,
    mul_comm t (1-_)] at z
  refine z.trans_eq ?_
  unfold S
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have w (i : Fin q) : 0 < channel v u i k := by unfold channel; split <;> assumption
  unfold mix
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← add_div,← add_div]
  have := w i
  have := w j
  exact g _ _ (by positivity) (by positivity)

end
end LowOrder

namespace LowOrder
noncomputable section
open Real Finset PowerLift
set_option maxHeartbeats 2100000
variable {q : ℕ}

lemma low_sum {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    {p : ℝ} (hp : 0 < p) (pu : p < 1)
    (x y : Fin q → ℝ) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) :
    let c := (v-u)^2/(v+u)
    1-c+c*S p x y ≤ S p (out (channel v u) x) (out (channel v u) y) := by
  let c := (v-u)^2/(v+u)
  let W : Fin q → Fin q → ℝ := channel v u
  have hw (i j) : 0 < W i j := by unfold W channel; split <;> assumption
  have ox := output_pos hw nx sx
  have oy := output_pos hw ny sy
  obtain ⟨k,hk,pk⟩ := some_pos (show 0 < ∑ i, x i by rw [sx]; norm_num)
  let f := fun i => x i-y i
  let g := fun i => price p W x y i - (1-c)*x i - c*T p (x i) (y i)
  have hf : ∑ i, f i = 0 := by unfold f; rw [sum_sub_distrib,sx,sy,sub_self]
  have z : 0 ≤ ∑ i, g i := by
    apply balance _ ⟨k,hk⟩ f g hf
    intro i _ j _ a b ha hb h
    unfold f at h
    have de : a*x i+b*x j = a*y i+b*y j := by linarith only [h]
    have xi := nx i
    have yi := ny i
    have xj := nx j
    have yj := ny j
    rcases (show 0 ≤ a*x i+b*x j by positivity).eq_or_lt with eq|lt
    · have i0 : x i = 0 := by nlinarith
      have j0 : x j = 0 := by nlinarith
      have i1 : y i = 0 := by nlinarith
      have j1 : y j = 0 := by nlinarith
      simp [g,price,L,T,i0,j0,i1,j1,Real.zero_rpow hp.ne']
    have t := pair_raw hv hu hs hp pu i j (mul_nonneg ha.le xi) (mul_nonneg hb.le xj)
      (mul_nonneg ha.le yi) (mul_nonneg hb.le yj) lt de
    have z : S p (mix W i j (a*x i) (b*x j)) (mix W i j (a*y i) (b*y j)) ≤
        a*price p W x y i+b*price p W x y j := by
      unfold S price
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      have posMix (r s : ℝ) (hr : 0 ≤ r) (h0 : 0 ≤ s) (l : 0 < r+s) :
          0 < mix W i j r s m := by
        unfold mix
        rcases hr.eq_or_lt with eq|pos
        · rw [← eq,zero_mul,zero_add]
          exact mul_pos (by linarith) (hw j m)
        exact add_pos_of_pos_of_nonneg (mul_pos pos (hw i m)) (mul_nonneg h0 (hw j m).le)
      refine (tangent hp pu (ox m) (oy m) (posMix _ _ (by positivity) (by positivity) lt)
        (posMix _ _ (by positivity) (by positivity) (lt.trans_eq de))).trans_eq ?_
      unfold mix L; ring
    dsimp only at t
    rw [tscale p ha.le ha.le xi yi,tscale p hb.le hb.le xj yj,same p ha,same p hb] at t
    unfold g c W at *
    linarith only [t,z]
  unfold g at z
  rw [sum_sub_distrib,sum_sub_distrib,sum_price p W x y ox oy,← mul_sum,sx,mul_one,← mul_sum] at z
  change 1-c+c*(∑ i, T p (x i) (y i)) ≤ S p (out W x) (out W y)
  linarith only [z]

lemma sin_bound {p : ℝ} (hp : 0 < p) (pu : p < 1) (x y : Fin q → ℝ)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1)
    (i : Fin q) (xi : 0 < x i) (yi : 0 < y i) : 0 < S p x y ∧ S p x y ≤ 1 := by
  constructor
  · apply Finset.sum_pos' _ ⟨i,mem_univ _,pos p xi yi⟩
    intro j _
    exact mul_nonneg (rpow_nonneg (nx j) _) (rpow_nonneg (ny j) _)
  have h := sum_le_sum (s:=univ) (fun j _ => upperT hp pu (nx j) (ny j))
  rw [sum_add_distrib,← mul_sum,← mul_sum,sx,sy] at h
  simpa [S] using h

end
end LowOrder

namespace LowOrder
noncomputable section
open Real Finset PowerLift
set_option maxHeartbeats 1600000
variable {q : ℕ}

lemma directional (hq : 3 ≤ q) {v u : ℝ} (hv : 0 < v) (hu : 0 < u) (hs : v+((q:ℝ)-1)*u=1)
    {p : ℝ} (hp : 0 < p) (pu : p < 1)
    (x y : Fin q → ℝ) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) (i : Fin q) (xi : 0 < x i) (yi : 0 < y i) :
    0 ≤ renyi_div p x y ∧
    renyi_div p (qary_symmetric_channel_apply q v u x) (qary_symmetric_channel_apply q v u y)
      ≤ (v-u)^2/(v+u)*renyi_div p x y := by
  let c := (v-u)^2/(v+u)
  have c0 : 0 ≤ c := by unfold c; positivity
  have h : v+u < 1 := by
    have q3 : (3:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have c1 : c ≤ 1 := by
    apply (div_le_one (add_pos hv hu)).mpr
    nlinarith [mul_pos hv hu, mul_lt_mul_of_pos_left h (add_pos hv hu)]
  obtain ⟨a,b⟩ := sin_bound hp pu x y nx ny sx sy i xi yi
  have neg : 1/(p-1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr pu.le)
  have t := low_sum hv hu hs hp pu x y nx ny sx sy
  have k : T c (S p x y) 1 ≤ S p (out (channel v u) x) (out (channel v u) y) := by
    refine (conc c0 c1 a one_pos).trans ?_
    rw [mul_one,add_comm]
    exact t
  have d := Real.log_le_log (pos c a one_pos) k
  rw [logT a one_pos,log_one,mul_zero,add_zero] at d
  refine ⟨mul_nonneg_of_nonpos_of_nonpos neg (Real.log_nonpos a.le b),?_⟩
  change 1/(p-1)*log (S p (out (channel v u) x) (out (channel v u) y)) ≤ c*(1/(p-1)*log (S p x y))
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonpos_left d neg

end
end LowOrder

/-- Theorem 3(a): For any order 0 < ρ < 1, the Jeffreys-Rényi SDPI coefficient equals (v - u)² / (v + u). -/
theorem qary_symmetric_jeffreys_renyi_sdpi_sub_one
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    jeffreys_renyi_sdpi q v u ρ = (v - u) ^ 2 / (v + u) := by
  have bound : ∀ z ∈ PowerLift.quotients q v u ρ, z ≤ (v-u)^2/(v+u) := by
    rintro z ⟨x,y,⟨⟨nx,sx⟩,⟨ny,sy⟩,_,h⟩,rfl⟩
    rw [if_pos hρ_lt] at h
    obtain ⟨i,xi,yi⟩ := h
    obtain ⟨a,b⟩ := LowOrder.directional hq hv hu hsum hρ_pos hρ_lt x y nx ny sx sy i xi yi
    obtain ⟨d,e⟩ := LowOrder.directional hq hv hu hsum hρ_pos hρ_lt y x ny nx sy sx i yi xi
    have t : 0 ≤ jeffreys_renyi_div ρ x y := add_nonneg a d
    rcases t.eq_or_lt with n|r
    · rw [← n,div_zero]; positivity
    apply (div_le_iff₀ r).mpr
    unfold jeffreys_renyi_div
    rw [mul_add]
    exact add_le_add b e
  have bd : BddAbove (PowerLift.quotients q v u ρ) := ⟨_,bound⟩
  have n := PowerLift.antipodal_mem hq hv hu hsum hρ_pos hρ_lt.ne (t:=1/2) (by norm_num) (by norm_num)
  exact le_antisymm (csSup_le ⟨_,n⟩ bound)
    (qary_symmetric_sdpi_lower_of_bounded q hq v u hv hu hne hsum ρ hρ_pos hρ_lt.ne bd)
