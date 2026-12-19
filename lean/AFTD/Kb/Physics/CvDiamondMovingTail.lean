import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Tcs.Weight

/-!
# cv_diamond_moving_tail

Topic: quantum_mechanics   Node: bbc4b487cdf8

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Let μ be a probability on [0,1], 0<u≤b<1/1000, 0≤d≤bu² and μ([1−d,1])≥6179/10000. For j=0 through 14 suppose μ([(1−2jb)u,1]) is at least the j-th entry, starting at zero, of [630,636,644,656,673,697,729,768,812,856,895,923,941,952,957] divided by 1000. Then the same fifteen inequalities hold for the independent diamond step with u replaced by u+(1−40b)u².
-/

namespace DiamondLeak
open MeasureTheory Set
lemma strongJoin {x y a b : ℝ} (hx : x ∈ Icc a 1) (hy : y ∈ Icc b 1)
    (ha : 0 < a) (hb : 0 < b) :
    a+a*b*(1-a) ≤ cv_parallel x y := by
  let m := max x y
  let d := (1-x)*(1-y)
  have bm : a ≤ m := hx.1.trans (le_max_left _ _)
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  have au := hx.1.trans hx.2
  have bu := hy.1.trans hy.2
  have dm : d ≤ (1-a)*(1-b) :=
    mul_le_mul (by linarith [hx.1]) (by linarith [hy.1]) (sub_nonneg.mpr hy.2) (sub_nonneg.mpr au)
  have dn := mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bu)
  have h1 : a+a*b*(1-a) ≤ a/(a+(1-a)*(1-b)) := by
    apply (le_div_iff₀ (by linarith : 0 < a+(1-a)*(1-b))).mpr
    nlinarith only [mul_nonneg ha.le (sq_nonneg (b*(1-a)))]
  refine h1.trans ((div_le_div_iff₀ (by linarith : 0 < a+(1-a)*(1-b))
    (by linarith : 0 < m+d)).mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left dm ha.le,mul_le_mul_of_nonneg_right bm dn]

lemma parThree {μ : Measure ℝ} (h : good μ) {a b c d r w z : ℝ} (cl : 0 < c)
    (cb : c ≤ b) (ba : b ≤ a) (da : d ≤ a) (db : d ≤ b+b*c*(1-b))
    (rw' : r ≤ w) (wz : w ≤ z) (hr : r ≤ mass μ a) (hw : w ≤ mass μ b)
    (hz : z ≤ mass μ c) :
    2*r-r^2+(w-r)*(2*(z-r)-(w-r)) ≤ mass ((μ.prod μ).map par) d := by
  letI := h.1
  let X := Icc b 1 \ Icc a 1
  let Y := Icc c 1 \ Icc a 1
  let s := X ×ˢ Y ∪ Y ×ˢ X
  have mx : MeasurableSet X := measurableSet_Icc.diff measurableSet_Icc
  have my : MeasurableSet Y := measurableSet_Icc.diff measurableSet_Icc
  have mxy : X ⊆ Y := fun _ h => ⟨Icc_subset_Icc_left cb h.1,h.2⟩
  have ca := cb.trans ba
  have al := cl.le.trans ca
  have eq : (μ.prod μ).real s = (mass μ b-mass μ a)*(2*(mass μ c-mass μ a)-(mass μ b-mass μ a)) := by
    have e : (X ×ˢ Y) ∩ (Y ×ˢ X) = X ×ˢ X := by
      ext y
      exact ⟨fun t => ⟨t.1.1,t.2.2⟩, fun t => ⟨⟨t.1,mxy t.2⟩,⟨mxy t.1,t.2⟩⟩⟩
    have t := measureReal_union_add_inter (μ:=μ.prod μ) (s:=X ×ˢ Y) (my.prod mx)
    rw [e,measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,
      show μ.real X = mass μ b - mass μ a from measureReal_sdiff (Icc_subset_Icc_left ba) measurableSet_Icc,
      show μ.real Y = mass μ c - mass μ a from measureReal_sdiff (Icc_subset_Icc_left ca) measurableSet_Icc] at t
    unfold s
    linarith only [t]
  apply le_trans _ (leTail (μ:=μ) mpar (s:=cross a 0 ∪ s) ?_)
  · have ds : Disjoint (cross a 0) s := by
      apply disjoint_left.mpr
      rintro ⟨x,y⟩ (⟨hx,hy⟩|⟨hx,hy⟩) (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact h1.2 hx
      · exact h1.2 hx
      · exact h2.2 hy
      · exact h2.2 hy
    rw [measureReal_union ds ((mx.prod my).union (my.prod mx)),crossMass μ al,total h,eq]
    have m := (anti μ cl.le).trans_eq (total h)
    have j := anti μ cb
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr m),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr j),sq_nonneg (mass μ b-w),
      mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr rw')]
  rintro ⟨x,y⟩ ((⟨hx,hy⟩|⟨hx,hy⟩)|(⟨hx,hy⟩|⟨hx,hy⟩))
  · have x0 := Icc_subset_Icc_left al hx
    exact ⟨da.trans (hx.1.trans ((le_max_left _ _).trans (atLeast x0 hy))),(bounds x0 hy).1.2⟩
  · have y0 := Icc_subset_Icc_left al hy
    exact ⟨da.trans (hy.1.trans ((le_max_right _ _).trans (atLeast hx y0))),(bounds hx y0).1.2⟩
  · exact ⟨db.trans (strongJoin hx.1 hy.1 (cl.trans_le cb) cl),
      (bounds (Icc_subset_Icc_left (cl.le.trans cb) hx.1) (Icc_subset_Icc_left cl.le hy.1)).1.2⟩
  · have he : cv_parallel y x = cv_parallel x y := by unfold cv_parallel; rw [max_comm,mul_comm]
    exact ⟨(db.trans (strongJoin hy.1 hx.1 (cl.trans_le cb) cl)).trans_eq he,
      (bounds (Icc_subset_Icc_left cl.le hx.1) (Icc_subset_Icc_left (cl.le.trans cb) hy.1)).1.2⟩
end DiamondLeak

namespace DiamondLeak
open MeasureTheory Set
noncomputable section
def weight (j : ℕ) : ℝ :=
  (([630,636,644,656,673,697,729,768,812,856,895,923,941,952,957] : List ℝ)[j]?.getD 0)/1000
def band (μ : Measure ℝ) (u b : ℝ) :=
  ∀ j : ℕ, j ≤ 14 → weight j ≤ mass μ ((1-2*j*b)*u)
lemma weightRange (j : ℕ) (hj : j ≤ 14) : 6179/10000 ≤ weight j ∧ weight j ≤ 1 := by
  interval_cases j <;> norm_num [weight]
lemma weightStep (j : ℕ) (hj : j < 14) :
    let w := 6179/10000*(2*weight j-6179/10000)
    weight (j+1) ≤ 2*w-w^2 := by
  interval_cases j <;> norm_num [weight]
def raise (u b : ℝ) := u+(1-40*b)*u^2
lemma fastImprove {u b d : ℝ} (hu : u ∈ Ioc (0:ℝ) b) (hb : b ∈ Ioo (0:ℝ) (1/1000))
    (hd : d ∈ Icc (0:ℝ) (b*u^2)) :
    let a := 1-d
    let x := a*u
    let y := a*((1-28*b)*u)
    raise u b ≤ x+x*y*(1-x) := by
  have u0 := hu.1
  have ub := hu.2
  have b0 := hb.1
  have b1 := hb.2
  have d0 := hd.1
  have d1 := hd.2
  have db : d ≤ b := d1.trans (mul_le_of_le_one_right b0.le (by nlinarith))
  have aa : 0 ≤ 1-d := by linarith
  let x := (1-d)*u
  let y := (1-d)*((1-28*b)*u)
  have xx : u-b*u^2 ≤ x := by
    unfold x
    linarith only [mul_le_of_le_one_right d0 (show u ≤ 1 by linarith),d1]
  have xu : x ≤ b := by unfold x; nlinarith
  have xl : (1-b)*u ≤ x := mul_le_mul_of_nonneg_right (by linarith) u0.le
  have yl : (1-29*b)*u ≤ y := by
    unfold y
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) u0.le
  have xy : (1-30*b)*u^2 ≤ x*y := by
    refine le_trans ?_ (mul_le_mul xl yl (mul_nonneg (by linarith) u0.le) (mul_nonneg aa u0.le))
    rw [mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)
  have last : (1-31*b)*u^2 ≤ x*y*(1-x) := by
    have k := mul_le_mul xy (show 1-b ≤ 1-x by linarith) (by linarith)
      (le_trans (mul_nonneg (show 0 ≤ 1-30*b by linarith) (sq_nonneg u)) xy)
    refine le_trans ?_ k
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)
  change u+(1-40*b)*u^2 ≤ x+x*y*(1-x)
  linarith only [xx,last,mul_nonneg b0.le (sq_nonneg u)]

lemma lag {u b d w : ℝ} (hu : u ∈ Ioc (0:ℝ) b) (hb : b ∈ Ioo (0:ℝ) (1/1000))
    (hd : d ∈ Icc (0:ℝ) (b*u^2)) (hw : w ∈ Icc (2*b) 1) :
    (w-2*b)*raise u b ≤ (1-d)*(w*u) := by
  have h0 := hu.1
  have b0 := hb.1
  have db : d ≤ b := hd.2.trans (mul_le_of_le_one_right b0.le (by nlinarith [hu.2,hb.2]))
  have k : raise u b ≤ (1+b)*u := by unfold raise; nlinarith [hu.2,mul_nonneg b0.le (sq_nonneg u)]
  refine (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hw.1)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hw.2,hd.1]) h0.le
end
end DiamondLeak

open MeasureTheory Set DiamondLeak in
theorem cv_diamond_moving_tail {μ : Measure ℝ} (h : DiamondLeak.good μ)
    {u b d : ℝ} (hu : u ∈ Ioc (0:ℝ) b) (hb : b ∈ Ioo (0:ℝ) (1/1000))
    (hd : d ∈ Icc (0:ℝ) (b*u^2)) (hm : 6179/10000 ≤ DiamondLeak.mass μ (1-d))
    (hw : DiamondLeak.band μ u b) :
    DiamondLeak.band (DiamondLeak.step μ) (DiamondLeak.raise u b) b := by
  letI := h.1
  haveI := (nextGood h).1
  have u0 := hu.1
  have ub := hu.2
  have b0 := hb.1
  have b1 := hb.2
  have d0 := hd.1
  have db : d ≤ b := hd.2.trans (mul_le_of_le_one_right b0.le (by nlinarith))
  have uh : u ≤ 1-d := by linarith
  have ah : 0 < 1-d := by linarith
  intro j hj
  cases j with
  | zero =>
    have hv : 630/1000 ≤ DiamondLeak.mass μ u := by simpa [DiamondLeak.weight] using hw 0 (by decide)
    have hl : 957/1000 ≤ DiamondLeak.mass μ ((1-28*b)*u) := by
      convert hw 14 le_rfl using 1
      · norm_num [DiamondLeak.weight]
      · norm_num
    have k : 0 < (1-28*b)*u := mul_pos (by linarith) u0
    have ku : (1-28*b)*u ≤ u := by nlinarith
    have r := serTail h ah.le le_rfl (by norm_num) hm hm
    have w := serTail h u0.le uh (by norm_num) hm hv
    have z := serTail h k.le (ku.trans uh) (by norm_num) hm hl
    have ra : DiamondLeak.raise u b ≤ (1-d)*(1-d) := by
      unfold DiamondLeak.raise
      nlinarith [mul_nonneg b0.le (sq_nonneg u)]
    have l := parThree (seriesGood h) (mul_pos ah k) (mul_le_mul_of_nonneg_left ku ah.le)
      (mul_le_mul_of_nonneg_left uh ah.le) ra (fastImprove hu hb hd)
      (by norm_num) (by norm_num) r w z
    rw [splitLaw]
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,one_mul]
    exact le_trans (by norm_num [DiamondLeak.weight]) l
  | succ j =>
    have j1 : j < 14 := by omega
    have rj : (j:ℝ) ≤ 13 := by exact_mod_cast (by omega : j ≤ 13)
    have p1 : 2*b ≤ 1-2*(j:ℝ)*b := by nlinarith
    have p2 : 1-2*(j:ℝ)*b ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) b0.le]
    have he := (cv_diamond_two_levels h (mul_pos (by linarith) u0)
      ((mul_le_of_le_one_left u0.le p2).trans uh) (by norm_num) (weightRange j j1.le).1 hm (hw j j1.le)).2.1
    refine (weightStep j j1).trans (he.trans (DiamondLeak.anti _ ?_))
    rw [show 1-2*(↑(j+1):ℝ)*b = 1-2*(j:ℝ)*b-2*b by push_cast;ring]
    exact DiamondLeak.lag hu hb hd ⟨p1,p2⟩
