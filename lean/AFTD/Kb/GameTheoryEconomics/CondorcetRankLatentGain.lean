import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# condorcet_rank_latent_gain

Topic: social_choice   Node: f5e6abc3a47e

Provenance: helper lemma. OP-4157, IN-2670. Independent rank-gate approach to condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/latent_charges.md. Background on opposition in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

Let 0<u≤v≤1, g,h,a,b>0, 0<s<1, 0<q≤1, s(1−q)²≤q². Let c,d be nonnegative with c(1−a/g)=RankLogGain.alpha s q and either d(b/h−1)=RankLogGain.alpha s q or d=0 and b=1. Then v log(RankLogGain.blend (u/v) q) is at least (v−u)(RankLogGain.rate s q + RankLogGain.alpha s q times log((a/b)/s)) plus c times ((v−u) RankLogGain.debt a g − RankLogGain.debt u g) and d times ((v−u) RankLogGain.debt b h − RankLogGain.debt v h).
-/

namespace RankLogGain

lemma rise {a b : ℝ} (f d : ℝ → ℝ) (ab : a ≤ b)
    (H : ∀ x ∈ Set.Icc a b, HasDerivAt f (d x) x)
    (D : ∀ x ∈ Set.Icc a b, 0 ≤ d x) : f a ≤ f b := by
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x h => (H x h).continuousAt.continuousWithinAt)
    (fun x h => (H x (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun x h => by rw [(H x (interior_subset h)).deriv]; exact D x (interior_subset h))
    (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab

lemma fall {a b : ℝ} (f d : ℝ → ℝ) (ab : a ≤ b)
    (H : ∀ x ∈ Set.Icc a b, HasDerivAt f (d x) x)
    (D : ∀ x ∈ Set.Icc a b, d x ≤ 0) : f b ≤ f a := by
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x h => (H x h).continuousAt.continuousWithinAt)
    (fun x h => (H x (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun x h => by rw [(H x (interior_subset h)).deriv]; exact D x (interior_subset h))
    (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab

noncomputable def blend (x q : ℝ) := q+(1-q)*x

lemma pos {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (uq : q ≤ 1) : 0 < blend x q :=
  add_pos_of_pos_of_nonneg hq (mul_nonneg (sub_nonneg.mpr uq) hx.le)

noncomputable def gap (s q x : ℝ) := (x-s)*blend s q / blend x q - s*Real.log (x/s)
noncomputable def grad (s q x : ℝ) := (x-s)*(q^2-s*(1-q)^2*x) / (x*blend x q^2)

lemma gap_deriv {x q s : ℝ} (hx : 0 < x) (hq : 0 < q) (uq : q ≤ 1) (hs : 0 < s) :
    HasDerivAt (gap s q) (grad s q x) x := by
  have B := pos hx hq uq
  have D : HasDerivAt (fun y => blend y q) (1-q) x := by
    simpa only [mul_one,blend] using (((hasDerivAt_id' x).const_mul (1-q)).const_add q)
  have J := ((((hasDerivAt_id' x).sub_const s).mul_const (blend s q)).fun_div D B.ne').sub
    ((((hasDerivAt_id' x).div_const s).log (div_pos hx hs).ne').const_mul s)
  convert! J using 1
  unfold grad
  field_simp
  unfold blend
  ring

lemma ratio {x q s : ℝ} (hx : 0 < x) (ux : x ≤ 1)
    (hq : 0 < q) (uq : q ≤ 1) (hs : 0 < s) (us : s ≤ 1)
    (H : s*(1-q)^2 ≤ q^2) :
    s*Real.log (x/s) ≤ (x-s)*blend s q / blend x q := by
  have N (y : ℝ) (uy : y ≤ 1) : 0 ≤ q^2-s*(1-q)^2*y := by
    apply sub_nonneg.mpr
    exact (mul_le_of_le_one_right (by positivity) uy).trans H
  have W : gap s q s = 0 := by simp [gap,hs.ne']
  apply sub_nonneg.mp
  change 0 ≤ gap s q x
  rcases le_total x s with h|h
  · rw [← W]
    apply fall (gap s q) (grad s q) h
    · intro y hy
      exact gap_deriv (hx.trans_le hy.1) hq uq hs
    · intro y hy
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (N y (hy.2.trans us)))
        (mul_nonneg (hx.le.trans hy.1) (sq_nonneg _))
  · rw [← W]
    apply rise (gap s q) (grad s q) h
    · intro y hy
      exact gap_deriv (hs.trans_le hy.1) hq uq hs
    · intro y hy
      exact div_nonneg
        (mul_nonneg (sub_nonneg.mpr hy.1) (N y (hy.2.trans ux)))
        (mul_nonneg (hs.le.trans hy.1) (sq_nonneg _))

end RankLogGain

namespace RankLogGain

noncomputable def rate (s q : ℝ) := Real.log (blend s q) / (1-s)
noncomputable def alpha (s q : ℝ) :=
  s * ((1-s)*(1-q)/blend s q + Real.log (blend s q)) / (1-s)^2

lemma mix_deriv (x q : ℝ) : HasDerivAt (blend x) (1-x) q := by
  have H := (hasDerivAt_id' q).add (((hasDerivAt_id' q).const_sub 1).mul_const x)
  convert! H using 1
  ring

lemma rate_deriv {x q : ℝ} (hx : 0 < x) (ux : x < 1) (hq : 0 < q) (uq : q ≤ 1) :
    HasDerivAt (rate x) (1/blend x q) q := by
  have B := pos hx hq uq
  have I := sub_pos.mpr ux
  convert! (((mix_deriv x q).log B.ne').div_const (1-x)) using 1
  field_simp

lemma alpha_deriv {s q : ℝ} (hs : 0 < s) (us : s < 1) (hq : 0 < q) (uq : q ≤ 1) :
    HasDerivAt (alpha s) (-(s*(1-q))/blend s q^2) q := by
  have B := pos hs hq uq
  have I := sub_pos.mpr us
  have D := mix_deriv s q
  have J := ((((hasDerivAt_id' q).const_sub 1).const_mul (1-s)).fun_div D B.ne').add
    (D.log B.ne')
  convert! ((J.const_mul s).div_const ((1-s)^2)) using 1
  field_simp
  unfold blend
  ring

lemma alpha_nonneg {s q : ℝ} (hs : 0 < s) (us : s < 1) (hq : 0 < q) (uq : q ≤ 1) :
    0 ≤ alpha s q := by
  have R := fall (alpha s) (fun y => -(s*(1-y))/blend s y^2) uq
    (fun y hy => alpha_deriv hs us (hq.trans_le hy.1) hy.2)
    (fun y hy => div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hs.le (sub_nonneg.mpr hy.2))) (sq_nonneg _))
  simpa only [show alpha s 1 = 0 by simp [alpha,blend]] using R

lemma tangent {x q s : ℝ} (hx : 0 < x) (ux : x < 1)
    (hq : 0 < q) (uq : q ≤ 1) (hs : 0 < s) (us : s < 1)
    (H : s*(1-q)^2 ≤ q^2) :
    rate s q + alpha s q * Real.log (x/s) ≤ rate x q := by
  let F (y : ℝ) := rate x y - rate s y - alpha s y * Real.log (x/s)
  let D (y : ℝ) := 1/blend x y - 1/blend s y - (-(s*(1-y))/blend s y^2)*Real.log (x/s)
  have A (y : ℝ) (hy : y ∈ Set.Icc q 1) : HasDerivAt F (D y) y := by
    have yp := hq.trans_le hy.1
    exact ((rate_deriv hx ux yp hy.2).sub (rate_deriv hs us yp hy.2)).sub
      ((alpha_deriv hs us yp hy.2).mul_const _)
  have N (y : ℝ) (hy : y ∈ Set.Icc q 1) : D y ≤ 0 := by
    have yp := hq.trans_le hy.1
    have J : s*(1-y)^2 ≤ y^2 :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hy.1 1) 2) hs.le).trans
        (H.trans (pow_le_pow_left₀ hq.le hy.1 2))
    have K := sub_nonneg.mpr (ratio hx ux.le yp hy.2 hs us.le J)
    have B := pos hx yp hy.2
    have C := pos hs yp hy.2
    have L : D y = -(1-y)*gap s y x / (blend s y)^2 := by
      unfold D gap
      field_simp
      unfold blend
      ring
    rw [L]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hy.2)) K)
      (sq_nonneg _)
  have R := fall F D uq A N
  rw [show F 1 = 0 by simp [F,rate,alpha,blend]] at R
  unfold F at R
  linarith only [R]

end RankLogGain

namespace RankLogGain

noncomputable def debt (x g : ℝ) := x/g - 1 - Real.log (x/g)
noncomputable def price (s g q : ℝ) := alpha s q / (1-s/g)

lemma compare {s g u : ℝ} (hs : 0 < s) (hg : 0 < g) (hu : 0 < u) :
    debt s g - debt u g ≤ (1-s/g)*Real.log (u/s) := by
  have H := Real.log_le_sub_one_of_pos (div_pos hu hs)
  have W := mul_le_mul_of_nonneg_left H (div_pos hs hg).le
  have A : s/g * (u/s-1) = u/g-s/g := by field_simp
  rw [A] at W
  unfold debt
  rw [Real.log_div hs.ne' hg.ne', Real.log_div hu.ne' hg.ne']
  rw [Real.log_div hu.ne' hs.ne'] at W ⊢
  linarith only [W]

lemma discard {x g a w : ℝ} (hx : 0 < x) (hg : 0 < g) (hw : w ≤ 1) :
    w*debt a g - debt x g ≤ w*(debt a g - debt x g) := by
  have N : 0 ≤ debt x g := sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hx hg))
  linarith only [mul_le_of_le_one_left N hw]

lemma pay_left {u g a w k c : ℝ} (hu : 0 < u) (hg : 0 < g) (ha : 0 < a)
    (hw : 0 ≤ w) (uw : w ≤ 1) (hc : 0 ≤ c) (e : c*(1-a/g)=k) :
    c*(w*debt a g - debt u g) ≤ w*(k*Real.log (u/a)) := by
  calc
    _ ≤ c * (w*((1-a/g)*Real.log (u/a))) :=
      mul_le_mul_of_nonneg_left ((discard hu hg uw).trans
        (mul_le_mul_of_nonneg_left (compare ha hg hu) hw)) hc
    _ = _ := by rw [← e]; ring

lemma pay_right {v h b w k d : ℝ} (hv : 0 < v) (vh : v ≤ 1) (hh : 0 < h)
    (hb : 0 < b) (hw : 0 ≤ w) (uw : w ≤ 1) (hk : 0 ≤ k) (hd : 0 ≤ d)
    (e : d*(b/h-1)=k ∨ (d=0 ∧ b=1)) :
    d*(w*debt b h - debt v h) ≤ w*(k*Real.log (b/v)) := by
  rcases e with e|⟨rfl,rfl⟩
  · calc
      _ ≤ d * (w*((1-b/h)*Real.log (v/b))) :=
        mul_le_mul_of_nonneg_left ((discard hv hh uw).trans
          (mul_le_mul_of_nonneg_left (compare hb hh hv) hw)) hd
      _ = _ := by rw [← e, Real.log_div hv.ne' hb.ne', Real.log_div hb.ne' hv.ne']; ring
  · rw [zero_mul]
    exact mul_nonneg hw (mul_nonneg hk (Real.log_nonneg ((one_le_div hv).mpr vh)))

lemma ratios (u v a b s : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    Real.log ((a/b)/s) + Real.log (u/a) + Real.log (b/v) = Real.log ((u/v)/s) := by
  rw [Real.log_div (div_pos ha hb).ne' hs.ne', Real.log_div (div_pos hu hv).ne' hs.ne',
    Real.log_div ha.ne' hb.ne', Real.log_div hu.ne' hv.ne',
    Real.log_div hu.ne' ha.ne', Real.log_div hb.ne' hv.ne']
  ring

end RankLogGain

open RankLogGain

theorem condorcet_rank_latent_gain (u v g h a b s q c d : ℝ)
    (hu : 0 < u) (uv : u ≤ v) (hv : v ≤ 1) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (us : s < 1)
    (hq : 0 < q) (uq : q ≤ 1) (H : s*(1-q)^2 ≤ q^2)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ec : c*(1-a/g)=RankLogGain.alpha s q)
    (ed : d*(b/h-1)=RankLogGain.alpha s q ∨ (d=0 ∧ b=1)) :
    (v-u)*(RankLogGain.rate s q + RankLogGain.alpha s q * Real.log ((a/b)/s)) +
      c*((v-u)*RankLogGain.debt a g - RankLogGain.debt u g) + d*((v-u)*RankLogGain.debt b h - RankLogGain.debt v h) ≤
        v * Real.log (RankLogGain.blend (u/v) q) := by
  have vp := hu.trans_le uv
  have W : v-u ≤ 1 := by linarith
  have P := RankLogGain.pay_left hu hg ha (sub_nonneg.mpr uv) W hc ec
  have Q := RankLogGain.pay_right vp hv hh hb (sub_nonneg.mpr uv) W (RankLogGain.alpha_nonneg hs us hq uq) hd ed
  have R : (v-u)*(RankLogGain.rate s q + RankLogGain.alpha s q * Real.log ((u/v)/s)) ≤
      v * Real.log (RankLogGain.blend (u/v) q) := by
    rcases uv.eq_or_lt with e|e
    · subst v
      rw [sub_self, zero_mul, div_self hu.ne', show RankLogGain.blend 1 q = 1 by unfold RankLogGain.blend; ring,
        Real.log_one, mul_zero]
    · have B := (div_lt_one vp).mpr e
      have T := RankLogGain.tangent (div_pos hu vp) B hq uq hs us H
      apply (mul_le_mul_of_nonneg_left T (sub_nonneg.mpr uv)).trans
      apply le_of_eq
      have V := sub_pos.mpr B
      unfold RankLogGain.rate
      rw [← mul_div_assoc, div_eq_iff V.ne']
      field_simp
  rw [← RankLogGain.ratios u v a b s hu vp ha hb hs] at R
  linarith only [P,Q,R]
