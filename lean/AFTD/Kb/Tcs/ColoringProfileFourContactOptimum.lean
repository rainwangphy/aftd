import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileAnchorCost
import AFTD.Kb.Tcs.IsGraphIndepRadius

/-!
# coloring_profile_four_contact_optimum

Topic: information   Node: be4477fbdef1

Provenance: original. Related work: OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Use the two integer loads at which the prefix update and the common-load comparison are tight. The derivative inequalities control the entire ordered two-load grid by a quadratic expansion. The contact theorem rules out a smaller radius for every incidence pattern. The anchor cost at loads l,m,m,s₃ vanishes, proving attainability. This includes every positive integral multiple of (77,125,149,167), with loads (35,41,41,167) in the same units and reciprocal radius 252 times the multiplier, beyond the two independent unit updates. See experiments 90631, 90646, 90648 and Four.md.

Consider a nondecreasing list of four integer channel sizes s₀,s₁,s₂,s₃, each at least two. Fix real z>0 and E and integers 0≤l≤m with l≤s₀ and m≤s₁. Put (a,b,c,d)=z(s₀,s₁,s₂,s₃), i=lz, j=mz, x=1−b+j, y=1−c+j, w=1−d+j and H=xy+xw+yw−1. Assume d<1, z≤x, (a−i)i=(1−a+i)E, −z≤E−a+2i≤z, E+j=xyw, y+w≥1, x+yw≤1 and −(y+w)z≤H≤(y+w)z+(x−z) min(z,y+w−1). Then on some finite alphabet there are four distinct rows of the prescribed sizes covering it, with IsGraphIndepRadius z for the covered graph, whose shared-letter supports are nested by inclusion. Also, for any four rows of the same respective sizes on any finite alphabet, every covered-graph independence radius r satisfies z≤r. The competing rows need neither be distinct nor cover their alphabet. A support is the set of rows containing a letter. The nesting requirement compares every two supports of cardinality at least two by inclusion.
-/

namespace ColoringFour
noncomputable section
def slope4 (x y w : ℝ) := x*y+x*w+y*w-1
end
end ColoringFour
namespace ColoringLow
noncomputable section

def alpha (P Q R : ℝ) := (3-P-Q-R)/2
def mass (P Q R : ℝ) := 1-(1-P)/alpha P Q R
def cost (P Q R : ℝ) := (1-P^2-Q^2-R^2+2*P*Q*R)/(3-P-Q-R)
def gain (p q r : ℝ) := (p*q+p*r+q*r)^2/(p*q+p*r+q*r-p*q*r)
def extra (p a : ℝ) := p^3*(1-p)*(a*(1-a))/(p+(1-p)^2*(a*(1-a)))
def value (p q r x y z : ℝ) := p*x+q*y+r*z-x*y*z
variable {p q r P Q R x y z a : ℝ}

-- The denominator U - V can vanish only when both terms are zero.
private lemma wtFacts (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r = 1) :
    let U := p*q+p*r+q*r
    let V := p*q*r
    0 ≤ V ∧ V ≤ p*U ∧ V ≤ q*U ∧ V ≤ r*U ∧ ((U = 0 ∧ V = 0) ∨ 0 < U-V) := by
  intro U V
  have pq := mul_nonneg pn qn
  have pr := mul_nonneg pn rn
  have qr := mul_nonneg qn rn
  have un : 0 ≤ U := add_nonneg (add_nonneg pq pr) qr
  have vn : 0 ≤ V := mul_nonneg pq rn
  have vp : V ≤ p*U := by
    unfold U V
    linarith only [mul_nonneg pn (add_nonneg pq pr)]
  have vq : V ≤ q*U := by
    unfold U V
    linarith only [mul_nonneg qn (add_nonneg pq qr)]
  have vr : V ≤ r*U := by
    unfold U V
    linarith only [mul_nonneg rn (add_nonneg pr qr)]
  refine ⟨vn,vp,vq,vr,?_⟩
  rcases un.eq_or_lt with zero|up
  · rw [← zero,mul_zero] at vp
    exact Or.inl ⟨zero.symm,le_antisymm vp vn⟩
  · have eq : (p+q+r)*U = U := by rw [sm,one_mul]
    right
    linarith only [vp,vq,vr,eq,up]

-- Along a ray of constant normalized masses the cost is quadratic.
set_option maxHeartbeats 800000 in
private lemma wtCost {t : ℝ} (tp : 0 < t) (sm : p+q+r = 1)
    (ep : P = 1-t*(1-p)) (eq : Q = 1-t*(1-q)) (er : R = 1-t*(1-r)) :
    cost P Q R = 2*t*(p*q+p*r+q*r)-t^2*(p*q+p*r+q*r-p*q*r) := by
  have sum : t*(p+q+r) = t := by rw [sm,mul_one]
  have den : 3-P-Q-R = 2*t := by linarith only [ep,eq,er,sum]
  unfold cost
  rw [den,ep,eq,er,show r = 1-p-q by linarith only [sm]]
  apply (div_eq_iff (mul_pos (show (0:ℝ) < 2 by norm_num) tp).ne').mpr
  ring

private lemma wtUpper {U V t : ℝ} (good : (U = 0 ∧ V = 0) ∨ 0 < U-V) :
    2*t*U-t^2*(U-V) ≤ U^2/(U-V) := by
  rcases good with ⟨u,v⟩|d
  · simp [u,v]
  · apply (le_div_iff₀ d).mpr
    linarith only [sq_nonneg (U-t*(U-V))]

private lemma wtMass {t : ℝ} (pn : 0 ≤ P) (one : 1 ≤ t) (ht : alpha P Q R = t) :
    0 ≤ mass P Q R ∧ P = 1-t*(1-mass P Q R) := by
  have tp := lt_of_lt_of_le zero_lt_one one
  unfold mass
  rw [ht]
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ tp).mpr (by linarith only [pn,one])
  · rw [sub_sub_cancel,mul_div_cancel₀ _ tp.ne',sub_sub_cancel]

private lemma wtCap {U V : ℝ} (d : 0 < U-V) (vp : V ≤ p*U) :
    0 ≤ 1-U/(U-V)*(1-p) := by
  apply sub_nonneg.mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ d).mpr (by linarith only [vp])

-- At a vertex use t = 1. Else the critical point t = U/(U-V) is feasible.
private lemma wtOptimal {U V : ℝ} (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r)
    (vn : 0 ≤ V) (vp : V ≤ p*U) (vq : V ≤ q*U) (vr : V ≤ r*U)
    (good : (U = 0 ∧ V = 0) ∨ 0 < U-V) :
    ∃ t : ℝ, 1 ≤ t ∧ 0 ≤ 1-t*(1-p) ∧ 0 ≤ 1-t*(1-q) ∧ 0 ≤ 1-t*(1-r) ∧
      2*t*U-t^2*(U-V) = U^2/(U-V) := by
  rcases good with ⟨u,v⟩|d
  · exact ⟨1,le_rfl,by linarith only [pn],by linarith only [qn],
      by linarith only [rn],by simp [u,v]⟩
  have one : 1 ≤ U/(U-V) := (le_div_iff₀ d).mpr (by linarith only [vn])
  refine ⟨U/(U-V),one,wtCap d vp,wtCap d vq,wtCap d vr,?_⟩
  apply (eq_div_iff d.ne').mpr
  calc
    (2*(U/(U-V))*U-(U/(U-V))^2*(U-V))*(U-V) =
        2*U*(U/(U-V)*(U-V))-(U/(U-V)*(U-V))^2 := by ring
    _ = U^2 := by rw [div_mul_cancel₀ _ d.ne']; ring

private lemma wtRecover {t : ℝ} (tp : 0 < t)
    (ht : alpha (1-t*(1-p)) Q R = t) : mass (1-t*(1-p)) Q R = p := by
  unfold mass
  rw [ht,sub_sub_cancel,mul_div_cancel_left₀ _ tp.ne',sub_sub_cancel]

private lemma wtRatio {k : ℝ} (pn : 0 ≤ p) (pl : p < 1) (kn : 0 ≤ k) :
    ((1-p)*(p+(1-p)*k))^2/((1-p)*(p+(1-p)^2*k)) =
      p*(1-p)+(1-p)*k-p^3*(1-p)*k/(p+(1-p)^2*k) := by
  have dk := mul_nonneg (sq_nonneg (1-p)) kn
  rcases (add_nonneg pn dk).eq_or_lt with zero|d
  · have ep : p = 0 := by linarith only [zero,pn,dk]
    subst p
    have ek : k = 0 := by linarith only [zero]
    subst k
    norm_num
  have hcancel (A b D C : ℝ) (hd : D ≠ 0) :
      (A-C/D)*(b*D) = A*(b*D)-b*C := by
    rw [sub_mul,mul_left_comm (C/D),div_mul_cancel₀ _ hd]
  apply (div_eq_iff (mul_pos (sub_pos.mpr pl) d).ne').mpr
  rw [hcancel _ _ _ _ d.ne']
  ring

lemma normalize
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1) :
    let i := mass P Q R
    let j := mass Q P R
    let k := mass R P Q
    0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ i+j+k = 1 ∧ cost P Q R ≤ gain i j k := by
  dsimp only
  let t := alpha P Q R
  have one : 1 ≤ t := by unfold t alpha; linarith only [sm]
  have tp := lt_of_lt_of_le zero_lt_one one
  have den : 3-P-Q-R = 2*t := by unfold t alpha; ring
  have hq : alpha Q P R = t := by unfold t alpha; ring
  have hr : alpha R P Q = t := by unfold t alpha; ring
  obtain ⟨p0,ep⟩ := wtMass pn one (show alpha P Q R = t from rfl)
  obtain ⟨q0,eq⟩ := wtMass qn one hq
  obtain ⟨r0,er⟩ := wtMass rn one hr
  have sum : mass P Q R + mass Q P R + mass R P Q = 1 := by
    apply mul_left_cancel₀ tp.ne'
    linarith only [den,ep,eq,er]
  refine ⟨p0,q0,r0,sum,?_⟩
  rw [wtCost tp sum ep eq er]
  obtain ⟨_,_,_,_,good⟩ := wtFacts p0 q0 r0 sum
  exact wtUpper good

lemma optimizer
    (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r = 1) :
    ∃ P Q R : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ R ∧ P+Q+R ≤ 1 ∧
      mass P Q R=p ∧ mass Q P R=q ∧ mass R P Q=r ∧ cost P Q R=gain p q r := by
  obtain ⟨vn,vp,vq,vr,good⟩ := wtFacts pn qn rn sm
  obtain ⟨t,one,np,nq,nr,hg⟩ := wtOptimal pn qn rn vn vp vq vr good
  have tp := lt_of_lt_of_le zero_lt_one one
  have sum : (1-t*(1-p))+(1-t*(1-q))+(1-t*(1-r)) = 3-2*t := by
    linarith only [show t*(p+q+r) = t by rw [sm,mul_one]]
  refine ⟨1-t*(1-p),1-t*(1-q),1-t*(1-r),np,nq,nr,?_,?_,?_,?_,?_⟩
  · linarith only [sum,one]
  · apply wtRecover tp
    unfold alpha
    linarith only [sum]
  · apply wtRecover tp
    unfold alpha
    linarith only [sum]
  · apply wtRecover tp
    unfold alpha
    linarith only [sum]
  · exact (wtCost tp sm rfl rfl rfl).trans hg

lemma gain_formula (pn : 0 ≤ p) (pl : p < 1) (an : 0 ≤ a) (al : a ≤ 1/2) :
    gain p ((1-p)*a) ((1-p)*(1-a)) =
      p*(1-p)+(1-p)*(a*(1-a))-extra p a := by
  have kn : 0 ≤ a*(1-a) := mul_nonneg an (by linarith only [al])
  have sum : p*((1-p)*a)+p*((1-p)*(1-a))+((1-p)*a)*((1-p)*(1-a)) =
      (1-p)*(p+(1-p)*(a*(1-a))) := by ring
  have den : (1-p)*(p+(1-p)*(a*(1-a)))-p*((1-p)*a)*((1-p)*(1-a)) =
      (1-p)*(p+(1-p)^2*(a*(1-a))) := by ring
  unfold gain extra
  rw [sum,den]
  exact wtRatio pn pl kn

-- Write b = 1-x, v = 1-R and w = P+Q. The first cubic is used
-- at y = 1-x, the second at x*y = 1-x.
set_option maxHeartbeats 500000 in
private lemma left_lower_cubic {b v w : ℝ}
    (bn : 0 ≤ b) (vn : 0 ≤ v) (wv : w ≤ v) :
    0 ≤ 4*b*v^2 - 13*b^2*v + 12*b^3 + v*w^2 - 3*b^2*w := by
  rcases le_or_gt v b with h | h
  · have a := mul_nonneg (mul_nonneg bn (sub_nonneg.mpr h))
      (show 0 ≤ 3*b-v by linarith only [bn, h])
    have c := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr wv)
    linarith only [a, c, mul_nonneg vn (sq_nonneg w)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*v by linarith only [bn, h])
  have a := mul_nonneg (mul_nonneg bn (sq_nonneg (2*v-3*b)))
    (show 0 ≤ 4*v-b by linarith only [bn, h])
  linarith only [a, sq_nonneg (2*v*w-3*b^2)]

set_option maxHeartbeats 500000 in
private lemma left_upper_cubic {b v w : ℝ}
    (bn : 0 ≤ b) (vn : 0 ≤ v) (wv : w ≤ v) :
    0 ≤ 160*b^3 - 128*b^2*v + 30*b*v^2 - 32*b^2*w + 6*v*w^2 := by
  rcases le_or_gt (3*v) (4*b) with h | h
  · have a := mul_nonneg (mul_nonneg bn (sub_nonneg.mpr h))
      (show 0 ≤ 4*b-v by linarith only [vn, h])
    have c := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr wv)
    linarith only [a, c, mul_nonneg vn (sq_nonneg w)]
  apply le_of_mul_le_mul_left _ (show 0 < 3*v by linarith only [bn, h])
  have a := mul_nonneg (mul_nonneg bn (sq_nonneg (v-2*b)))
    (show 0 ≤ 45*v-12*b by linarith only [vn, h])
  have c := mul_nonneg (mul_nonneg bn (sq_nonneg b)) (sub_nonneg.mpr h.le)
  linarith only [a, c, sq_nonneg (3*v*w-8*b^2)]

-- The coefficient of (P-Q)^2 accounts for averaging the first two masses.
set_option maxHeartbeats 800000 in
private lemma left_lower (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (hx : 1/2 ≤ x) (xl : x ≤ 1) :
    1-P^2-Q^2-R^2+2*P*Q*R ≤ ((3-P-Q-R)*(1-x^2)-2*(1-R))*(1-x)+2*(1-R)*x := by
  have bn := sub_nonneg.mpr xl
  have vn : 0 ≤ 1-R := by linarith only [sm, pn, qn]
  have wv : P+Q ≤ 1-R := by linarith only [sm]
  have main := left_lower_cubic bn vn wv
  have c := mul_nonneg (show 0 ≤ 1+R by linarith only [rn]) (sq_nonneg (P-Q))
  have bp : 0 ≤ 1-2*(1-x) := by linarith only [hx]
  have a := mul_nonneg bp (sq_nonneg ((1-R)-2*(1-x)))
  have d := mul_nonneg bp (mul_nonneg (sq_nonneg (1-x)) (sub_nonneg.mpr wv))
  linarith only [main, c, a, d]

-- At x = 1/2 the preceding estimate gives the bound 3/8 on cost.
set_option maxHeartbeats 600000 in
private lemma left_diagonal (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (hx : 1/2 ≤ x) (xl : x ≤ 3/5) :
    1-P^2-Q^2-R^2+2*P*Q*R ≤ ((3-P-Q-R)*(1-x^2)-2*(1-R))*x+2*(1-R)*x := by
  have half := left_lower (x := 1/2) pn qn rn sm le_rfl (by norm_num)
  rw [show ((3-P-Q-R)*(1-(1/2 : ℝ)^2)-2*(1-R))*(1-(1/2 : ℝ))+2*(1-R)*(1/2 : ℝ) =
    (3-P-Q-R)*3/8 by ring] at half
  have d : 0 ≤ 3-P-Q-R := by linarith only [sm]
  have l : 0 ≤ 2*x-1 := by linarith only [hx]
  have r : 0 ≤ 3-2*x-4*x^2 := by
    have x0 : 0 ≤ x := by linarith only [hx]
    linarith only [xl, mul_le_mul_of_nonneg_right xl x0]
  linarith only [half, mul_nonneg d (mul_nonneg l r)]

-- When x is large the upper endpoint y = x can be outside the feasible
-- interval. Use the endpoint x*y = 1-x and clear the extra factor x.
set_option maxHeartbeats 1000000 in
private lemma left_upper (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (hx : 3/5 ≤ x) (xl : x ≤ 1) :
    x*(1-P^2-Q^2-R^2+2*P*Q*R) ≤
      ((3-P-Q-R)*(1-x^2)-2*(1-R))*(1-x)+x*(2*(1-R)*x) := by
  have bn := sub_nonneg.mpr xl
  have vn : 0 ≤ 1-R := by linarith only [sm, pn, qn]
  have wv : P+Q ≤ 1-R := by linarith only [sm]
  have main := left_upper_cubic bn vn wv
  have c := mul_nonneg (mul_nonneg (show 0 ≤ x by linarith only [hx])
    (show 0 ≤ 1+R by linarith only [rn])) (sq_nonneg (P-Q))
  have bp : 0 ≤ 2-5*(1-x) := by linarith only [hx]
  have a := mul_nonneg bp (sq_nonneg ((1-R)-2*(1-x)))
  have d := mul_nonneg bp (mul_nonneg (sq_nonneg (1-x)) (sub_nonneg.mpr wv))
  have f := mul_nonneg bp (mul_nonneg vn (sq_nonneg (P+Q)))
  linarith only [main, c, a, d, f]

-- The interface also allows x > 1, in which case y is negative.
set_option maxHeartbeats 600000 in
private lemma left_beyond (pn : 0 ≤ P) (qn : 0 ≤ Q) (sm : P+Q+R ≤ 1)
    (hx : 1 < x) (lim : x+x*y ≤ 1) :
    1-P^2-Q^2-R^2+2*P*Q*R ≤ ((3-P-Q-R)*(1-x^2)-2*(1-R))*y+2*(1-R)*x := by
  have yn : y ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < x by linarith only [hx])
    linarith only [hx, lim]
  have xn : 1-x^2 ≤ 0 := by linarith only [sq_nonneg (x-1), hx]
  have d : 0 ≤ 3-P-Q-R := by linarith only [sm]
  have vn : 0 ≤ 1-R := by linarith only [sm, pn, qn]
  have a := mul_nonneg d (mul_nonneg_of_nonpos_of_nonpos xn yn)
  have c := mul_nonneg vn (show 0 ≤ x-y-1 by linarith only [hx, yn])
  linarith only [a, c, sq_nonneg (1-R), sq_nonneg (P-Q), mul_nonneg vn (mul_nonneg pn qn)]

set_option maxHeartbeats 800000 in
private lemma left_linear (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (hx : 1/2 ≤ x) (hy : 1-x ≤ y) (yx : y ≤ x) (lim : x+x*y ≤ 1) :
    1-P^2-Q^2-R^2+2*P*Q*R ≤ ((3-P-Q-R)*(1-x^2)-2*(1-R))*y+2*(1-R)*x := by
  rcases le_or_gt x 1 with xl | xg
  · rcases le_total 0 ((3-P-Q-R)*(1-x^2)-2*(1-R)) with hp | hn
    · have low := left_lower pn qn rn sm hx xl
      linarith only [low, mul_le_mul_of_nonneg_left hy hp]
    rcases le_or_gt x (3/5) with xs | xb
    · have mid := left_diagonal pn qn rn sm hx xs
      linarith only [mid, mul_le_mul_of_nonpos_left yx hn]
    have up := left_upper pn qn rn sm xb.le xl
    have xy : x*y ≤ 1-x := by linarith only [lim]
    apply le_of_mul_le_mul_left _ (show 0 < x by linarith only [hx])
    linarith only [up, mul_le_mul_of_nonpos_left xy hn]
  exact left_beyond pn qn sm xg lim

private lemma left_mass_mul (sm : P+Q+R ≤ 1) :
    mass P Q R * (3-P-Q-R) = 1+P-Q-R := by
  have ap : 0 < alpha P Q R := by unfold alpha; linarith only [sm]
  have h : 3-P-Q-R = 2*alpha P Q R := by unfold alpha; ring
  unfold mass
  rw [h, sub_mul, one_mul, mul_left_comm ((1-P)/alpha P Q R) 2 (alpha P Q R),
    div_mul_cancel₀ _ ap.ne']
  linarith only [h]

set_option maxHeartbeats 600000 in
lemma left_endpoint
    (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (hx : 1/2 ≤ x) (hy : 1-x ≤ y) (yx : y ≤ x) (lim : x+x*y ≤ 1) :
    cost P Q R ≤ value (mass P Q R) (mass Q P R) (mass R P Q) x x y := by
  have hd : 0 < 3-P-Q-R := by linarith only [sm]
  have wp := left_mass_mul sm
  have wq : mass Q P R * (3-P-Q-R) = 1+Q-P-R := by
    rw [show 3-P-Q-R = 3-Q-P-R by ring]
    exact left_mass_mul (P := Q) (Q := P) (R := R) (by linarith only [sm])
  have wr : mass R P Q * (3-P-Q-R) = 1+R-P-Q := by
    rw [show 3-P-Q-R = 3-R-P-Q by ring]
    exact left_mass_mul (P := R) (Q := P) (R := Q) (by linarith only [sm])
  have base := left_linear pn qn rn sm hx hy yx lim
  unfold cost value
  apply (div_le_iff₀ hd).mpr
  linarith only [base, congrArg (fun t : ℝ => t*x) wp,
    congrArg (fun t : ℝ => t*x) wq, congrArg (fun t : ℝ => t*y) wr]

private lemma boundarySquare {A B T u v : ℝ}
    (bn : 0 ≤ B) (un : 0 ≤ u) (uv : u ≤ v) (vt : v ≤ T)
    (asq : A^2 = 4*u*T) (bsq : 4*v*T ≤ B^2) : A-u ≤ B-v := by
  have au : A ≤ T+u := by
    apply le_of_sq_le_sq _ (add_nonneg ((un.trans uv).trans vt) un)
    linarith only [asq, sq_nonneg (T-u)]
  have gap : 0 ≤ 4*T-2*A-(v-u) := by linarith only [au,uv,vt]
  have ab : A+(v-u) ≤ B := by
    apply le_of_sq_le_sq _ bn
    linarith only [asq,bsq,mul_nonneg (sub_nonneg.mpr uv) gap]
  linarith only [ab]

private lemma boundaryInterior {X Y b : ℝ}
    (xp : 0 < x) (yp : 0 < y) (an : 0 ≤ a) (al : a ≤ 1/2)
    (ax : 1-a < x) (ay : a < y) (prod : X*Y = x*y)
    (bn : 0 ≤ b) (ba : b ≤ a) (ratio : b*(X+Y) = Y) :
    b*X+(1-b)*Y-b*(1-b) ≤ a*x+(1-a)*y-a*(1-a) := by
  have an' : 0 ≤ 1-a := by linarith only [al]
  have bn' : 0 ≤ 1-b := by linarith only [ba,al]
  apply boundarySquare (T := x*y)
  · exact add_nonneg (mul_nonneg an xp.le) (mul_nonneg an' yp.le)
  · exact mul_nonneg bn bn'
  · have h : 0 ≤ 1-a-b := by linarith only [ba,al]
    linarith only [mul_nonneg (sub_nonneg.mpr ba) h]
  · exact (mul_le_mul ay.le ax.le an' yp.le).trans_eq (mul_comm y x)
  · have h : b*X-(1-b)*Y = 0 := by linarith only [ratio]
    have hz : (b*X-(1-b)*Y)^2 = 0 := by simp [h]
    rw [← prod]
    linarith only [hz]
  · linarith only [sq_nonneg (a*x-(1-a)*y)]

private lemma boundaryKeep {X Y : ℝ}
    (xp : 0 < x) (an : 0 ≤ a) (xx : x ≤ X) (prod : X*Y = x*y)
    (ha : a*(X+Y) ≤ Y) :
    a*X+(1-a)*Y-a*(1-a) ≤ a*x+(1-a)*y-a*(1-a) := by
  have h : 0 ≤ (1-a)*Y-a*x := by
    linarith only [ha,mul_le_mul_of_nonneg_left xx an]
  have eq : (1-a)*(X*Y) = (1-a)*(x*y) := by rw [prod]
  apply le_of_mul_le_mul_left _ xp
  linarith only [eq,mul_nonneg (sub_nonneg.mpr xx) h]

lemma boundary
    (hx : 1/2 ≤ x) (hy : 1-x ≤ y) (yx : y ≤ x) (lim : x+x*y ≤ 1)
    (an : 0 ≤ a) (al : a ≤ 1/2) (ax : 1-a < x) (ay : a < y) :
    ∃ X Y b : ℝ, 1/2 ≤ X ∧ 1-X ≤ Y ∧ Y ≤ X ∧ X+X*Y=1 ∧ X*Y=x*y ∧
      0 ≤ b ∧ b ≤ a ∧ b*X+(1-b)*Y-b*(1-b) ≤ a*x+(1-a)*y-a*(1-a) := by
  let X := 1-x*y
  let Y := x*y/X
  have xp : 0 < x := by linarith only [hx]
  have yp : 0 < y := an.trans_lt ay
  have xx : x ≤ X := by
    dsimp [X]
    linarith only [lim]
  have xlim : X ≤ 1 := sub_le_self _ (mul_nonneg xp.le yp.le)
  have xp' : 0 < X := xp.trans_le xx
  have yp' : 0 < Y := div_pos (mul_pos xp yp) xp'
  have prod : X*Y = x*y := mul_div_cancel₀ _ xp'.ne'
  have edge : X+X*Y = 1 := by
    rw [prod]
    dsimp [X]
    ring
  have bot : 1-X ≤ Y := by
    linarith only [edge,mul_le_mul_of_nonneg_right xlim yp'.le]
  have yy : Y ≤ y := by
    apply le_of_mul_le_mul_left _ xp'
    rw [prod]
    exact mul_le_mul_of_nonneg_right xx yp.le
  have top : Y ≤ X := (yy.trans yx).trans xx
  have den : 0 < X+Y := add_pos xp' yp'
  rcases le_total a (Y/(X+Y)) with h|h
  · refine ⟨X,Y,a,hx.trans xx,bot,top,edge,prod,an,le_rfl,?_⟩
    exact boundaryKeep xp an xx prod ((le_div_iff₀ den).mp h)
  · have bn := (div_pos yp' den).le
    refine ⟨X,Y,Y/(X+Y),hx.trans xx,bot,top,edge,prod,bn,h,?_⟩
    exact boundaryInterior xp yp an al ax ay prod bn h (div_mul_cancel₀ _ den.ne')

lemma left_gain (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r=1)
    (hx : 1/2 ≤ x) (hy : 1-x ≤ y) (yx : y ≤ x) (lim : x+x*y ≤ 1) :
    gain p q r ≤ value p q r x x y := by
  obtain ⟨P,Q,R,hp,hq,hr,H,e,f,g,c⟩ := optimizer pn qn rn sm
  have v := left_endpoint hp hq hr H hx hy yx lim
  rwa [c,e,f,g] at v

lemma extra_mono {b : ℝ} (pn : 0 ≤ p) (pl : p < 1)
    (bn : 0 ≤ b) (ba : b ≤ a) (al : a ≤ 1/2) : extra p b ≤ extra p a := by
  rcases eq_or_lt_of_le pn with h|h
  · subst p; simp [extra]
  have pa := sub_nonneg.mpr (show a ≤ 1 by linarith)
  have pb := sub_nonneg.mpr (show b ≤ 1 by linarith)
  have an := bn.trans ba
  have m : b*(1-b) ≤ a*(1-a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ba) (show 0 ≤ 1-b-a by linarith)]
  have l : 0 ≤ 1-p := sub_nonneg.mpr pl.le
  unfold extra
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ p^4*(1-p) by positivity)]

lemma right_param (pn : 0 ≤ p) (pl : p < 1)
    (hx : 1/2 ≤ x) (hy : 1-x ≤ y) (yx : y ≤ x) (lim : x+x*y ≤ 1)
    (an : 0 ≤ a) (al : a ≤ 1/2) :
    gain p ((1-p)*a) ((1-p)*(1-a)) ≤
      value p ((1-p)*a) ((1-p)*(1-a)) (1-x*y) x y := by
  rw [gain_formula pn pl an al]
  have qp := sub_pos.mpr pl
  by_cases h : 1-a < x ∧ a < y
  · obtain ⟨X,Y,b,u,v,t,g,f,bn,ba,le⟩ := boundary hx hy yx lim an al h.1 h.2
    have bl := ba.trans al
    have cg := left_gain pn (mul_nonneg qp.le bn)
      (mul_nonneg qp.le (show 0 ≤ 1-b by linarith)) (by ring) u v t (le_of_eq g)
    rw [gain_formula pn pl bn bl] at cg
    have eq : X = 1-x*y := by linarith only [g,f]
    unfold value at cg ⊢
    rw [show X*X*Y=(1-x*y)*(x*y) by rw [mul_assoc,f,eq]] at cg
    have a1 := mul_le_mul_of_nonneg_left le qp.le
    rw [eq] at a1 cg
    linarith only [cg,a1,extra_mono pn pl bn ba al]
  have sign : (x-(1-a))*(y-a) ≤ 0 := by
    rcases le_or_gt x (1-a) with h1|h1
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1)
        (sub_nonneg.mpr (by linarith))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1.le)
      (sub_nonpos.mpr (le_of_not_gt fun h2 => h ⟨h1,h2⟩))
  have ep : 0 ≤ extra p a := by
    have nn : 0 ≤ 1-a := by linarith
    unfold extra
    positivity
  unfold value
  linarith only [sq_nonneg (x*y-p),ep,mul_nonpos_of_nonneg_of_nonpos qp.le sign]

lemma right_ordered (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r=1)
    (hx : 1/2 ≤ x) (hy : 1-x ≤ y) (yx : y ≤ x) (lim : x+x*y ≤ 1) (qr : q ≤ r) :
    gain p q r ≤ value p q r (1-x*y) x y := by
  rcases lt_or_eq_of_le (show p ≤ 1 by linarith) with pl|pl
  · have hp := sub_pos.mpr pl
    have v := right_param pn pl hx hy yx lim (div_nonneg qn hp.le)
      ((div_le_iff₀ hp).mpr (by linarith))
    rwa [show (1-p)*(1-q/(1-p))=r by
      rw [mul_sub,mul_div_cancel₀ _ hp.ne']; linarith,
      mul_div_cancel₀ _ hp.ne'] at v
  have e : q = 0 := by linarith
  have f : r = 0 := by linarith
  rw [pl,e,f]
  simp [gain,value]
  linarith only [sq_nonneg (1-x*y)]

lemma region (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r) (sm : p+q+r=1)
    (xx : x ≤ z) (yx : y ≤ x) (sum : 1 ≤ x+y) (lim : z+x*y ≤ 1) :
    gain p q r ≤ value p q r z x y := by
  have hx : 1/2 ≤ x := by linarith
  have hy : 1-x ≤ y := by linarith
  have l : x+x*y ≤ 1 := by linarith
  rcases le_total (x*y) p with h|h
  · have a := left_gain pn qn rn sm hx hy yx l
    unfold value at a ⊢
    linarith only [a,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr xx)]
  have a : gain p q r ≤ value p q r (1-x*y) x y := by
    rcases le_total q r with qr|rq
    · exact right_ordered pn qn rn sm hx hy yx l qr
    have b := right_ordered pn rn qn (by linarith only [sm]) hx hy yx l rq
    rw [show gain p r q = gain p q r by unfold gain; ring] at b
    unfold value at b ⊢
    linarith only [b,mul_nonneg (sub_nonneg.mpr rq) (sub_nonneg.mpr yx)]
  unfold value at a ⊢
  linarith only [a,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-z-x*y by linarith)]

variable {s t u E m : ℝ}

lemma funds (pn : 0 ≤ P) (qn : 0 ≤ Q) (rn : 0 ≤ R) (sm : P+Q+R ≤ 1)
    (st : s ≤ t) (tu : t ≤ u)
    (above : 1 ≤ (1-t+m)+(1-u+m)) (below : 1-s+m+(1-t+m)*(1-u+m) ≤ 1)
    (test : E+m ≤ (1-s+m)*(1-t+m)*(1-u+m)) :
    1-P^2-Q^2-R^2+2*P*Q*R ≤
      (1+P-Q-R)*(1-s)+(1+Q-P-R)*(1-t)+(1+R-P-Q)*(1-u)-(3-P-Q-R)*E := by
  obtain ⟨ip,jp,kp,total,co⟩ := normalize pn qn rn sm
  have shape := region ip jp kp total
    (show 1-t+m ≤ 1-s+m by linarith only [st])
    (show 1-u+m ≤ 1-t+m by linarith only [tu]) above below
  have c := co.trans shape
  have hs : 0 < 3-P-Q-R := by linarith only [sm]
  unfold cost value at c
  have mon := (div_le_iff₀ hs).mp c
  have i := left_mass_mul (P := P) (Q := Q) (R := R) sm
  have j := left_mass_mul (P := Q) (Q := P) (R := R) (by linarith only [sm])
  have k := left_mass_mul (P := R) (Q := P) (R := Q) (by linarith only [sm])
  linarith only [mon,mul_le_mul_of_nonneg_left test hs.le,
    congrArg (fun v => v*(1-s+m)) i,congrArg (fun v => v*(1-t+m)) j,
    congrArg (fun v => v*(1-u+m)) k]
end
end ColoringLow
open ColoringHigh ColoringLow ColoringDiff ColoringProjection Finset in
theorem coloring_profile_projection_contact {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E r m : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (zp : 0 < z) (bd : Budget z F E) (gm : grid z m) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    let u := (T.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → m ≤ s →
    1 ≤ (1-t+m)+(1-u+m) → 1-s+m+(1-t+m)*(1-u+m) ≤ 1 →
    tests z E s t u → z ≤ r := by
  intro s t u sz st tu ul ms above below test
  have mn := gm.nonneg zp
  have tl := tu.trans_lt ul
  have f : (1-t)*(1-u) ≤ s := by
    linarith only [below,mn,mul_nonneg (sub_nonneg.mpr tl.le) mn,
      mul_nonneg (sub_nonneg.mpr ul.le) mn, sq_nonneg m]
  by_contra! small
  obtain ⟨P,Q,V,i,j,k,sm,lt⟩ :=
    coloring_profile_projection_deficit hr zp bd small sz st tu ul f test
  have pn : 0 ≤ P := (show 0 ≤ ((solo R S T).card:ℝ)*z by positivity).trans i
  have qn : 0 ≤ Q := (show 0 ≤ ((solo S R T).card:ℝ)*z by positivity).trans j
  have rn : 0 ≤ V := (show 0 ≤ ((solo T R S).card:ℝ)*z by positivity).trans k
  have tt := test m m gm gm le_rfl ms (ms.trans st) ((ms.trans st).trans tu)
  unfold chain at tt
  exact lt.not_ge (funds pn qn rn sm.le st tu above below (by linarith only [tt]))
namespace ColoringFour
open Finset ColoringAnchor

private lemma cost_blocks {l m n : ℕ} (lm : l ≤ m) (mn : m ≤ n)
    {f : ℕ → ℝ} {a b c : ℝ}
    (h₀ : ∀ i, i < l → f i = a)
    (h₁ : ∀ i, l ≤ i → i < m → f i = b)
    (h₂ : ∀ i, m ≤ i → i < n → f i = c) :
    ∑ i ∈ range n, f i = (l:ℝ)*a + ((m:ℝ)-l)*b + ((n:ℝ)-m)*c := by
  have hl : ∑ i ∈ range l, f i = (l:ℝ)*a := by
    have e : ∀ i ∈ range l, f i = a := fun i hi => h₀ i (mem_range.mp hi)
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]
  have hm : ∑ i ∈ range (m-l), f (l+i) = ((m:ℝ)-l)*b := by
    have e : ∀ i ∈ range (m-l), f (l+i) = b := by
      intro i hi
      have h := mem_range.mp hi
      exact h₁ (l+i) (by omega) (by omega)
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub lm]
  have hn : ∑ i ∈ range (n-m), f (m+i) = ((n:ℝ)-m)*c := by
    have e : ∀ i ∈ range (n-m), f (m+i) = c := by
      intro i hi
      have h := mem_range.mp hi
      exact h₂ (m+i) (by omega) (by omega)
    rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul, Nat.cast_sub mn]
  have split₁ := sum_range_add f l (m-l)
  have split₂ := sum_range_add f m (n-m)
  rw [Nat.add_sub_of_le lm, hl, hm] at split₁
  rw [Nat.add_sub_of_le mn, split₁, hn] at split₂
  exact split₂

lemma cost_four {s : Fin 4 → ℕ} {l m : ℕ} {z : ℝ} (lm : l ≤ m) (mu : m ≤ s 3)
    (ls : l ≤ s 0) (ms : m ≤ s 1) (mt : m ≤ s 2) :
    cost s ![l,m,m,s 3] 3 z =
      (1-(s 0:ℝ)*z+(l:ℝ)*z)*((1-(s 1:ℝ)*z+(m:ℝ)*z)*(1-(s 2:ℝ)*z+(m:ℝ)*z)*
        (1-(s 3:ℝ)*z+(m:ℝ)*z)-(m:ℝ)*z+(l:ℝ)*z)-(l:ℝ)*z := by
  let d₀ := 1-((s 0-l:ℕ):ℝ)*z
  let d₁ := 1-((s 1-m:ℕ):ℝ)*z
  let d₂ := 1-((s 2-m:ℕ):ℝ)*z
  let f := fun j : ℕ => (if j < l then 1 else d₀) *
    (if j < m then 1 else d₁) * (if j < m then 1 else d₂)
  have e : cost s ![l,m,m,s 3] 3 z =
      d₀ * d₁ * d₂ - z * ∑ j : Fin (s 3), f j.val := by
    unfold cost
    simp only [Fin.prod_univ_four]
    change d₀ * d₁ * d₂ * (1 - ((s 3 - s 3 : ℕ) : ℝ) * z) -
      z * (∑ j : Fin (s 3), f j.val *
        (if j.val < s 3 then 1 else 1 - ((s 3 - s 3 : ℕ) : ℝ) * z)) = _
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, ite_self, mul_one]
  have low : ∀ i, i < l → f i = 1 := by
    intro i h
    simp [f,h,h.trans_le lm]
  have mid : ∀ i, l ≤ i → i < m → f i = d₀ := by
    intro i h k
    simp [f,not_lt.mpr h,k]
  have high : ∀ i, m ≤ i → i < s 3 → f i = d₀ * d₁ * d₂ := by
    intro i h _
    simp [f,not_lt.mpr h,not_lt.mpr (lm.trans h)]
  rw [e, Fin.sum_univ_eq_sum_range f, cost_blocks lm mu low mid high]
  dsimp [d₀,d₁,d₂]
  rw [Nat.cast_sub ls,Nat.cast_sub ms,Nat.cast_sub mt]
  ring

end ColoringFour


namespace ColoringFour
noncomputable section
open Finset ColoringHigh ColoringProjection ColoringAnchor
variable {z E s t u l m : ℝ}
lemma spacing (zp : 0 < z) (gl : grid z l) (gm : grid z m) (lt : l < m) : l+z ≤ m := by
  obtain ⟨a,rfl⟩ := gl
  obtain ⟨b,rfl⟩ := gm
  have h : a < b := by exact_mod_cast (mul_lt_mul_iff_left₀ zp).mp lt
  have k : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b from h)
  linarith only [mul_le_mul_of_nonneg_right k zp.le]

lemma row_start {a : ℕ} (zp : 0 < z) (gl : grid z l)
    (al : (a:ℝ)*z < 1) (asE : (a:ℝ)*z + E ≤ 1)
    (tight : ((a:ℝ)*z-l)*l = (1-(a:ℝ)*z+l)*E)
    (lo : -z ≤ E-(a:ℝ)*z+2*l) (hi : E-(a:ℝ)*z+2*l ≤ z) :
    Allows z 0 E a := by
  refine ⟨al,asE,by linarith only [hi,gl.nonneg zp],?_⟩
  intro j _
  have gj : grid z ((j:ℝ)*z) := ⟨j,rfl⟩
  rcases lt_trichotomy ((j:ℝ)*z) l with h|h|h
  · have w := spacing zp gj gl h
    linarith only [tight,mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ l-(j:ℝ)*z-(E-(a:ℝ)*z+2*l) by linarith only [hi,w])]
  · rw [h]; linarith only [tight]
  have w := spacing zp gl gj h
  linarith only [tight,mul_nonneg (sub_nonneg.mpr h.le)
    (show 0 ≤ (j:ℝ)*z-l+(E-(a:ℝ)*z+2*l) by linarith only [lo,w])]

lemma ordered {x y w d e : ℝ}
    (zp : 0 < z) (xz : 0 ≤ x-z) (xl : x ≤ 1) (xdp : 0 ≤ x+d)
    (h : 1 ≤ y+w) (ord : d ≤ e)
    (ds : d=0 ∨ z ≤ d ∨ d = -z ∨ d ≤ -2*z)
    (es : e=0 ∨ e ≤ -z ∨ z ≤ e)
    (low : -(y+w)*z ≤ slope4 x y w)
    (up : slope4 x y w ≤ (y+w)*z+(x-z)*min z (y+w-1)) :
    0 ≤ (x+d)*(e^2+(y+w-1)*(e-d)) + d*(slope4 x y w+(y+w)*d) := by
  have hy : 0 ≤ y+w := by linarith only [h]
  have pos : 0 ≤ e^2+(y+w-1)*(e-d) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ord))
  have p := mul_nonneg xdp pos
  rcases ds with rfl|large|eq|small
  · simpa only [zero_mul,add_zero] using p
  · exact add_nonneg p (mul_nonneg (zp.le.trans large)
      (by linarith only [low,mul_le_mul_of_nonneg_left large hy]))
  · subst d
    have wgt : z*min z (y+w-1) ≤ e^2+(y+w-1)*(e- -z) := by
      rcases es with eq|lt|gt
      · rw [eq]
        linarith only [mul_le_mul_of_nonneg_left (min_le_right z (y+w-1)) zp.le]
      · have e2 : e^2 ≥ z^2 := by
          linarith only [mul_nonneg (show 0 ≤ -z-e by linarith only [lt])
            (show 0 ≤ z-e by linarith only [lt,zp])]
        linarith only [e2,mul_le_mul_of_nonneg_left (min_le_left z (y+w-1)) zp.le,
          mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ord)]
      have e2 : e^2 ≥ z^2 := by linarith only [mul_nonneg (sub_nonneg.mpr gt) (show 0 ≤ e+z by linarith only [gt,zp])]
      linarith only [e2,mul_le_mul_of_nonneg_left (min_le_left z (y+w-1)) zp.le,
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ord)]
    linarith only [mul_le_mul_of_nonneg_left wgt xz,mul_le_mul_of_nonneg_left up zp.le]
  have b : slope4 x y w+(y+w)*d ≤ 0 := by
    linarith only [up,mul_le_mul_of_nonneg_left (min_le_left z (y+w-1)) xz,
      mul_le_mul_of_nonneg_left small hy,mul_le_mul_of_nonneg_right (xl.trans h) zp.le,
      sq_nonneg z]
  exact add_nonneg p (mul_nonneg_of_nonpos_of_nonpos (by linarith only [small,zp]) b)
set_option maxHeartbeats 1400000 in
lemma test_four {x y w : ℝ} (zp : 0 < z) (gm : grid z m)
    (ms : m ≤ s) (sl : s < 1)
    (hx : x=1-s+m) (hy : y=1-t+m) (hw : w=1-u+m)
    (xz : z ≤ x) (h : 1 ≤ y+w) (eq : E+m=x*y*w)
    (lo : -(y+w)*z ≤ slope4 x y w)
    (hi : slope4 x y w ≤ (y+w)*z+(x-z)*min z (y+w-1)) : tests z E s t u := by
  intro i j gi gj ij _ _ _
  have ds : i-m=0 ∨ z ≤ i-m ∨ i-m = -z ∨ i-m ≤ -2*z := by
    rcases lt_trichotomy i m with a|a|a
    · have n := spacing zp gi gm a
      rcases n.eq_or_lt with b|b
      · exact Or.inr (Or.inr (Or.inl (by linarith only [b])))
      have q := spacing zp (gi.add (show grid z z from ⟨1,by simp⟩)) gm b
      exact Or.inr (Or.inr (Or.inr (by linarith only [q])))
    · exact Or.inl (by linarith only [a])
    · exact Or.inr (Or.inl (by linarith only [spacing zp gm gi a]))
  have es : j-m=0 ∨ j-m ≤ -z ∨ z ≤ j-m := by
    rcases lt_trichotomy j m with a|a|a
    · exact Or.inr (Or.inl (by linarith only [spacing zp gj gm a]))
    · exact Or.inl (by linarith only [a])
    · exact Or.inr (Or.inr (by linarith only [spacing zp gm gj a]))
  have p := ordered zp (sub_nonneg.mpr xz) (show x ≤ 1 by linarith only [ms,hx])
    (show 0 ≤ x+(i-m) by linarith only [sl,hx,gi.nonneg zp]) h
    (sub_le_sub_right ij m) ds es lo hi
  unfold slope4 at p
  rw [hx,hy,hw] at p eq
  unfold chain
  linarith only [p,eq]

lemma image4 {n : ℕ} (D : Fin 4 → Finset (Fin n)) :
    univ.image D = insert (D 3) (insert (D 2) (insert (D 1) {D 0})) := by
  ext U
  simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  rintro (h|h|h|h)
  · exact ⟨3,h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨0,h.symm⟩

end
end ColoringFour

open ColoringFour ColoringAnchor ColoringProjection Finset in
set_option maxHeartbeats 1800000 in
theorem coloring_profile_four_contact_optimum {s : Fin 4 → ℕ} {l m : ℕ} {z E : ℝ}
    (size : ∀ i, 2 ≤ s i) (zp : 0 < z)
    (o1 : s 0 ≤ s 1) (o2 : s 1 ≤ s 2) (o3 : s 2 ≤ s 3)
    (ls : l ≤ s 0) (lm : l ≤ m) (ms : m ≤ s 1) :
    let a := (s 0:ℝ)*z
    let b := (s 1:ℝ)*z
    let c := (s 2:ℝ)*z
    let d := (s 3:ℝ)*z
    let i := (l:ℝ)*z
    let j := (m:ℝ)*z
    let x := 1-b+j
    let y := 1-c+j
    let w := 1-d+j
    d < 1 → z ≤ x →
    (a-i)*i = (1-a+i)*E → -z ≤ E-a+2*i → E-a+2*i ≤ z →
    E+j = x*y*w → 1 ≤ y+w → x+y*w ≤ 1 →
    -(y+w)*z ≤ slope4 x y w → slope4 x y w ≤ (y+w)*z+(x-z)*min z (y+w-1) →
    (∃ (q : ℕ) (A : Fin 4 → Finset (Fin q)), Function.Injective A ∧
      (∀ k, (A k).card = s k) ∧ univ.biUnion A = univ ∧
      IsGraphIndepRadius (coloring_profile_covered_graph (univ.image A)) z ∧
      ColoringAnchor.nested A) ∧
    ∀ (q : ℕ) (D : Fin 4 → Finset (Fin q)), (∀ k, (D k).card = s k) →
      ∀ r : ℝ, IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r → z ≤ r := by
  intro a b c d i j x y w dl xz eq lo hi contact above below low high
  have scale {k t : ℕ} (ord : k ≤ t) : (k:ℝ)*z ≤ (t:ℝ)*z :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ord) zp.le
  have ab : a ≤ b := scale o1
  have bc : b ≤ c := scale o2
  have cd : c ≤ d := scale o3
  have jb : j ≤ b := scale ms
  have bl := bc.trans_lt (cd.trans_lt dl)
  have al := ab.trans_lt bl
  have yn : 0 ≤ y := by unfold y j; linarith only [cd,dl,show 0 ≤ (m:ℝ)*z by positivity]
  have yl : y ≤ 1 := by unfold y; linarith only [jb,bc]
  have wl : w ≤ 1 := by unfold w; linarith only [jb,bc,cd]
  have ae : a+E ≤ 1 := by
    have f := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right yn wl).trans yl)
      (zp.le.trans xz)
    have q : x = 1-b+j := rfl
    linarith only [f,contact,q,ab]
  have sz : 2*z ≤ b := by simpa only [Nat.cast_ofNat] using scale (size 1)
  have allow := ColoringFour.row_start (a:=s 0) zp (show ColoringHigh.grid z i from ⟨l,rfl⟩)
    al ae eq lo hi
  have test := test_four (x:=x) (y:=y) (w:=w) (t:=c) (u:=d) zp (show ColoringHigh.grid z j from ⟨m,rfl⟩)
    jb bl rfl rfl rfl xz above contact low high
  have bound (q : ℕ) (D : Fin 4 → Finset (Fin q)) (hd : ∀ k, (D k).card = s k)
      (r : ℝ) (hr : IsGraphIndepRadius (coloring_profile_covered_graph (univ.image D)) r) :
      z ≤ r := by
    rw [image4] at hr
    have bd : Budget z {D 0} E :=
      Budget.add Budget.empty (show Allows z 0 E (D 0).card by rw [hd]; exact allow)
    have step := coloring_profile_projection_contact hr zp bd
        (show ColoringHigh.grid z j from ⟨m,rfl⟩)
    simp only [hd] at step
    exact step sz bc cd dl jb above below test
  refine ⟨?_,bound⟩
  have lim (k : Fin 4) : (s k:ℝ)*z ≤ 1 := by
    fin_cases k
    · exact al.le
    · exact bl.le
    · exact cd.trans dl.le
    · exact dl.le
  have mt := ms.trans o2
  have mu := mt.trans o3
  have validK : valid s ![l,m,m,s 3] 3 := by
    refine ⟨rfl,?_,?_⟩
    · intro k
      fin_cases k
      · exact lm.trans mu
      · exact mu
      · exact mu
      · exact le_rfl
    · intro k
      fin_cases k
      · exact ls
      · exact ms
      · exact mt
      · exact le_rfl
  have tight : cost s ![l,m,m,s 3] 3 z ≤ 0 := by
    rw [cost_four lm mu ls ms mt]
    change (1-a+i)*(x*y*w-j+i)-i ≤ 0
    rw [← contact]
    linarith only [eq]
  obtain ⟨q,A,r,inj,sz',cover,hr,nest,rz⟩ :=
    coloring_profile_anchor_cost size zp lim validK tight
  have er := le_antisymm rz (bound q A sz' r hr)
  exact ⟨q,A,inj,sz',cover,er ▸ hr,nest⟩
