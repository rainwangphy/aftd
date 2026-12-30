import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionVirtual
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionReversed
import AFTD.Kb.Tcs.ColoringProfileProjectionWide
import AFTD.Kb.Tcs.ColoringProfileProjectionIntersection
import AFTD.Kb.Tcs.ColoringProfileProjectionExposed
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionSharpScale
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileProjectionTangent
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileFourContactOptimum
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionPlanes
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_paired

Topic: information   Node: 132ad0aaacb0

Provenance: helper lemma. OP-4256, IN-3388. Toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum for unequal sizes, using the vertex deletion method of OP-3937. Related questions in arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Apply the two-row grid dichotomy to a query of arbitrary width with u=1−L. Strict positivity at the endpoint follows by a first-row budget strictly below 1−t. On the contact branch the low cubic excludes a virtual query-charge failure even with a negative singleton length. In the reversed window the first two intersections and the grid force enough room. Adapt the clique and small-grid proof to this virtual length. Pass to the limit from smaller activities.

Assume Safe F z E at z>0 for a finite family F on Fin n. Append rows R,S, writing s,t for their cardinalities times z. Suppose 2z≤s≤t, L>0, t+L≤1, E≤(1−s)(s+z), UnitSlope z E s t (1−L) implies L≤t+z and ColoringHigh.tests z E s t (1−L). Then Safe holds for the augmented family at z with budget L.
-/

namespace ColoringVirtual
open ColoringPin ColoringHigh ColoringProjection ColoringDiff ColoringTerminalPlane
open Finset
noncomputable section

variable {z j X Y T E u s t : ℝ}

lemma quarter (v : Frame z E j X Y T) : (1-Y)*T ≤ 1/4 := by
  linarith only [sq_nonneg (T-1/2),mul_nonneg (sub_nonneg.mpr v.gz.le) v.tp.le]

lemma fits (v : Frame z E j X Y T) (lt : X < Y) : j+X ≤ 1-T := by
  by_contra! h
  have zp := v.zp
  have vg := cutGrid zp v.yg v.xg v.xy
  have vj : Y-X+z ≤ j := jump zp v.jg vg (by linarith only [v.tu,h])
  have vx := jump zp v.yg v.xg lt
  have jj : 2*z ≤ j := by linarith only [vx,vj]
  have ub : 4*j ≤ 1-X := by
    linarith only [v.en,v.left,mul_le_mul_of_nonneg_left (quarter v)
      (show 0 ≤ 1-X by linarith only [lt,v.yl])]
  have cost : 6*j < 1-z := by linarith only [h,vj,ub,v.gz]
  have small : j < 3*z := by
    by_contra! big
    have a : z ≤ 1/18 := by linarith only [cost,big]
    linarith only [v.high,quarter v,v.gz,h,vj,cost,big,mul_lt_mul_of_pos_left v.gz zp,
      mul_le_mul_of_nonneg_left a zp.le]
  have j2 : j=2*z := by
    rcases jj.eq_or_lt with e|e
    · exact e.symm
    linarith only [small,jump zp v.jg (show grid z (2*z) from ⟨2,by norm_num⟩) e]
  have z13 : 13*z < 1 := by linarith only [cost,j2]
  have y7 : 6*z+z ≤ Y := jump zp v.yg (show grid z (6*z) from ⟨6,by norm_num⟩)
    (by linarith only [h,j2,z13,vx,v.gz])
  linarith only [j2,h,vj,vx,v.gz,z13,y7,v.high,quarter v,
    mul_le_mul_of_nonneg_left z13.le zp.le,mul_lt_mul_of_pos_left v.gz zp]

lemma room (v : Frame z E j X Y T) (lt : X < Y) : E+j+Y+z < 1 := by
  have a := jump v.zp v.yg v.xg lt
  linarith only [v.xb,a,v.left,v.tu,mul_nonneg (v.xn.le.trans v.xy)
      (sub_nonneg.mpr v.gp.le),
    mul_nonneg v.xn.le (mul_nonneg (sub_nonneg.mpr v.yl.le) v.tp.le)]


lemma light (v : Frame z E j X Y T) (a : s=j+X) (b : t=j+Y) (c : u=j+1-T) :
    (1-t)*(1-u)+(1-s)*(1-u)+(1-s)*(1-t) ≤ 1 := by
  have jn := v.jn
  have qu := quarter v
  have ul : u < 1 := by linarith only [c,v.jt]
  have tl : t < 1 := by linarith only [b,v.tu,v.jt]
  have sl : s < 1 := by linarith only [v.xy,a,b,tl]
  have main : (1-Y)*T+(1-X)*T+(1-X)*(1-Y) ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr v.gz.le)
      (show 0 ≤ 1-(1-Y)*T by linarith only [qu]),
      mul_nonneg (show 0 ≤ X-(1-Y)*T by linarith only [v.zp,v.low])
        (show 0 ≤ 1-Y+T by linarith only [v.yl,v.tp])]
  have a1 : 1-s ≤ 1-X := by linarith only [a,jn]
  have b1 : 1-t ≤ 1-Y := by linarith only [b,jn]
  have c1 : 1-u ≤ T := by linarith only [c,jn]
  have xn := sub_nonneg.mpr (v.xy.trans v.yl.le)
  exact (add_le_add (add_le_add (mul_le_mul b1 c1 (sub_nonneg.mpr ul.le)
    (sub_nonneg.mpr v.yl.le)) (mul_le_mul a1 c1 (sub_nonneg.mpr ul.le) xn))
    (mul_le_mul a1 b1 (sub_nonneg.mpr tl.le) xn)).trans main

def hole (n : ℕ) (z u : ℝ) (R S D : Finset (Fin n)) : ℝ :=
  ((solo D R S).card:ℝ)*z + (u-(D.card:ℝ)*z)

variable {n : ℕ} {R S D : Finset (Fin n)} {k l h p q v f g r : ℝ}

lemma identity (R S D : Finset (Fin n)) (z u : ℝ) :
    hole n z u R S D = u-((D ∩ S).card:ℝ)*z-((D ∩ R).card:ℝ)*z+((core R S D).card:ℝ)*z := by
  unfold hole
  linarith only [(ColoringShort.counts R S D z).2.1]


lemma equal_room (a : Frame z E j Y Y T) (size : 3*z ≤ Y) :
    3*z+j ≤ 1-T := by
  have zp := a.zp
  rcases le_or_gt (4*z) Y with h|h
  · have ub : 4*j ≤ 1-Y := by
      linarith only [a.en,a.left,mul_le_mul_of_nonneg_left (quarter a) (sub_nonneg.mpr a.yl.le)]
    linarith only [ub,a.tu,a.gz,h]
  have eq := (ColoringShort.two_or_three zp a.yg a.yz h).resolve_left
    (by intro hi; linarith only [hi,zp,size])
  by_cases zero : j = 0
  · linarith only [a.tu,zero,eq]
  have jz := jump zp a.jg (show grid z 0 from ⟨0,by simp⟩) (a.jn.lt_of_ne (Ne.symm zero))
  have m : Y/3 ≤ (1-Y)^2*Y := by
    linarith only [a.en,a.left,eq,jz,mul_le_mul_of_nonneg_left a.gz.le (sq_nonneg (1-Y))]
  have e := (mul_le_mul_iff_left₀ a.xn).mp (show (1:ℝ)/3*Y ≤ (1-Y)^2*Y by linarith only [m])
  by_contra! bad
  have yl := mul_self_le_mul_self (sub_nonneg.mpr a.yl.le)
    (show 1-Y ≤ 4/7 by linarith only [bad,eq,a.gz,a.xj])
  linarith only [yl,e]


lemma width (a : Frame z E j X Y T)
    (hs : s=j+X) (ht : t=j+Y) (hu : u=j+1-T)
    (kb : k ≤ j+z) (left : l+z ≤ s)
    (other : X=Y → l ≤ j+z) (sm : Y=2*z → k=j ∧ l=j)
    (hn : 0 ≤ h) (vv : v = u-k-l+h)
    (pg : grid z p) (pl : p+l ≤ s) (qk : q+k ≤ t) (kl : j ≤ k) :
    0 ≤ v ∧ (X=Y → z ≤ v) ∧ (v < z → p+q+v+E < 1) := by
  have zp := a.zp
  rcases a.xy.eq_or_lt with eq|lt
  · subst X
    have hi : z ≤ v := by
      rcases le_or_gt (3*z) Y with size|size
      · linarith only [equal_room a size,other rfl,kb,hu,hn,vv]
      have y := (ColoringShort.two_or_three zp a.yg a.yz
        (by linarith only [size,zp])).resolve_right size.ne
      linarith only [hu,hn,vv,(sm y).1,(sm y).2,a.tu,a.xj,zp]
    exact ⟨zp.le.trans hi,fun _ => hi,fun lt => (lt.not_ge hi).elim⟩
  have f := fits a lt
  refine ⟨by linarith only [f,hs,hu,kb,left,hn,vv],fun h => (lt.ne h).elim,?_⟩
  intro small
  have pz : p ≤ z := by
    by_contra! high
    have g := jump zp pg (show grid z z from ⟨1,by simp⟩) high
    linarith only [f,hs,hu,kb,hn,vv,pl,small,g]
  rcases a.jn.eq_or_lt with e|e
  · linarith only [hu,kb,left,hs,hn,vv,small,e,a.tu,jump zp a.yg a.xg lt]
  have g := jump zp a.jg (show grid z 0 from ⟨0,by simp⟩) e
  linarith only [g,pz,ht,qk,kl,small,room a lt]
end
end ColoringVirtual


namespace ColoringVirtual
noncomputable section
open ColoringPin ColoringProjection ColoringHigh ColoringDiff Finset

def Attack {n : ℕ} (F : Finset (Finset (Fin n))) (R S U : Finset (Fin n)) (q z u : ℝ) :=
  ∃ V : Finset (Fin n) → ℝ, Rec (insert S (insert R F)) (q*z) V ∧
    (∀ A, 0 < V A) ∧ 1-q*u < charge (insert S (insert R F)) V (q*z) (univ \ U) U

variable {z E q j u X Y T d : ℝ} {n : ℕ} {R S U : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ}

lemma Attack.swap (a : Attack F R S U q z u) : Attack F S R U q z u := by
  unfold Attack at *
  rw [insert_comm R S]
  exact a

set_option maxHeartbeats 1200000 in
lemma pull (v : Limit z E j X Y T d)
    (hr : Attack F R S U q z u)
    (qp : 0 < q) (qu : q < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y)
    (ut : u = j+1-T) (load : ((U ∩ S).card:ℝ)*z = j+z)
    (rW : Rec (insert R F) (q*z) W) :
    let G := univ \ (U ∪ S)
    let F' := insert R F
    PaidPair q z j Y T d
      (charge F' W (q*z) G (U ∩ S)) (charge F' W (q*z) G (S \ U))
      (charge F' W (q*z) G (U \ S)) (cross F' W (q*z) G (S \ U) (U \ S)) := by
  have rp := mul_pos qp v.zp
  have rl : q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have a := bd.step (R := R) v.zp (by linarith only [v.zp,v.toFrame.zl]) (v.allows rs)
  have safe := a.2 q qp qu.le
  obtain ⟨V,rv,pos,lack⟩ := hr
  have obs := readout rp rl rW rv safe pos U
  dsimp only at obs
  rw [mul_left_comm (S.card:ℝ) q z,mul_left_comm ((U ∩ S).card:ℝ) q z,st,load] at obs
  apply atTop qp qu obs
  rw [ut] at lack
  linarith only [lack,qu]

lemma floor_test (v : Limit z E j X Y T d)
    (hr : Attack F R S U q z u)
    (qp : 0 < q) (qu : q < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y)
    (ut : u = j+1-T) (load : ((U ∩ S).card:ℝ)*z = j+z) :
    z^2 < (1-z)*d := by
  have rp := mul_pos qp v.zp
  have rl : q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have safe := (bd.step (R := R) v.zp (by linarith only [v.zp,v.toFrame.zl]) (v.allows rs)).2 q qp qu.le
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have r : Rec (insert R F) (q*z) W := rr
  have pos (A) := (safe W r A).1
  have b := pull v hr qp qu bd rs st ut load r
  dsimp only at b
  exact lowerD v b (ColoringDiff.charge_floor rp rl r pos _ _) (ColoringDiff.charge_floor rp rl r pos _ _)

lemma step_two (v : Limit z E j X Y T d)
    (hr : Attack F R S U q z u)
    (qp : 0 < q) (qu : q < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y)
    (ut : u = j+1-T) (load : ((U ∩ S).card:ℝ)*z = j+z)
    (y2 : Y = 2*z) : False := by
  let G := univ \ (U ∪ S)
  let D := S \ U
  let O := U \ S
  let I := U ∩ S
  have rp := mul_pos qp v.zp
  have small : q*z + q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have rl : q*z < 1 := by linarith only [rp,small]
  have safe := (bd.step (R := R) v.zp (by linarith only [v.zp,v.toFrame.zl]) (v.allows rs)).2 q qp qu.le
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have r : Rec (insert R F) (q*z) W := rr
  have b := pull v hr qp qu bd rs st ut load r
  dsimp only at b
  have gd : Disjoint G D := by simp [disjoint_left,G,D]; tauto
  have go : Disjoint G O := by simp [disjoint_left,G,O]; tauto
  have gi : Disjoint G I := by simp [disjoint_left,G,I]; tauto
  have doo : Disjoint D O := by simp [disjoint_left,D,O]; tauto
  have di : Disjoint D I := by simp [disjoint_left,D,I]; tauto
  have io : Disjoint I O := by simp [disjoint_left,I,O]; tauto
  exact b.small_step v y2 (two_rules rp small r (toQueries rp safe univ) gd go gi doo di io)
set_option maxHeartbeats 1800000 in
lemma finishK (v : Limit z E j Y Y T d)
    (hr : Attack F R S U q z u)
    (qp : 0 < q) (qu : q < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+Y) (st : (S.card:ℝ)*z = j+Y)
    (ut : u = j+1-T) (us : ((U ∩ S).card:ℝ)*z = j+z)
    (ur : ((U ∩ R).card:ℝ)*z = j+z)
    (none : ((core R S U).card:ℝ)*z = 0) (jj : j+z = Y-z)
    (bounds : (4*z ≤ Y ∧ Y ≤ 1/6) ∨ (Y = 3*z ∧ z ≤ 1/7)) :
    False := by
  let G := univ \ (U ∪ S)
  let D := S \ U
  let O := U \ S
  let I := U ∩ S
  let p := ((G ∩ R).card:ℝ)*z
  let c := ((D ∩ R).card:ℝ)*z
  have info := ColoringResidualK.partition_classes rs ur jj none
  obtain ⟨pc,ob,iz⟩ := info
  have rp := mul_pos qp v.zp
  have rl : q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have safe := (bd.step (R := R) v.zp (by linarith only [v.zp,v.toFrame.zl]) (v.allows rs)).2 q qp qu.le
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have r : Rec (insert R F) (q*z) W := rr
  have pos (A) := (safe W r A).1
  have b := pull v hr qp qu bd rs st ut us r
  dsimp only at b
  have nc : 0 ≤ p := by unfold p; have := v.zp; positivity
  have gc : grid z c := ⟨_,rfl⟩
  obtain ⟨_,_,yl,ql⟩ := b.range v
  have go : Disjoint G O := by simp [disjoint_left,G,O]; tauto
  have di : Disjoint D I := by simp [disjoint_left,D,I]; tauto
  have hR : R ∈ insert R F := mem_insert_self _ _
  have old := (toQueries rp safe univ W r).2 (G ∪ O) (D ∪ I)
    (by simp [disjoint_left,G,O,D,I]; tauto) (subset_univ _)
  have pr : ((G ∩ R).card:ℝ)*(q*z) = q*p := mul_left_comm _ _ _
  have cr : ((D ∩ R).card:ℝ)*(q*z) = q*c := mul_left_comm _ _ _
  have vr : ((O ∩ R).card:ℝ)*(q*z) = q*(Y-z) := by
    rw [mul_left_comm,show ((O ∩ R).card:ℝ)*z = Y-z from ob]
  have ir : ((I ∩ R).card:ℝ)*(q*z) = 0 := by
    rw [mul_left_comm,show ((I ∩ R).card:ℝ)*z = 0 from iz,mul_zero]
  have hit := ColoringClique.hit_charge rp r pos hR G O
  dsimp only at hit
  rw [pr,vr] at hit
  apply ColoringResidualK.eliminate v.zp bounds qp qu ql v.dp v.db nc gc pc (hit.trans_lt yl)
  have cg := ColoringClique.row_gain rp r pos hR go di
  dsimp only at cg
  rw [cr,vr,ir,zero_mul,add_zero] at cg
  have ce : charge (insert R F) W (q*z) G (D ∪ I) =
      charge (insert R F) W (q*z) G D + charge (insert R F) W (q*z) G I := by
    unfold charge
    rw [sum_union di,mul_add]
  rw [ce] at cg
  have bet := b.single v (P := q*c*(q*(Y-z))*(q*(Y-z)-q*z)/(1-q*(Y-z))) (Or.inl (by
    apply cg.trans
    apply mul_le_mul_of_nonneg_left _ (b.eps v).le
    linarith only [old]))
  have lag := mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr qu.le)) (sub_nonneg.mpr v.jt.le)
  have unpaid := mul_nonneg rp.le b.slack
  linarith only [lag,unpaid,bet]


lemma equal_rows (h : Frame z E j Y Y T)
    (hr : Attack F R S U q z u)
    (bd : Strong F z E) (qp : 0 < q) (qu : q < 1)
    (rs : (R.card:ℝ)*z = j+Y) (st : (S.card:ℝ)*z = j+Y)
    (ut : u = j+1-T) (us : ((U ∩ S).card:ℝ)*z = j+z)
    (ur : ((U ∩ R).card:ℝ)*z = j+z)
    (none : ((core R S U).card:ℝ)*z = 0) (jj : j+z = Y-z)
    (bounds : (4*z ≤ Y ∧ Y ≤ 1/6) ∨ Y = 3*z) :
    False := by
  obtain ⟨d,v⟩ := ColoringPin.limit h
  apply finishK v hr qp qu bd rs st ut us ur none jj
  rcases bounds with big|big
  · exact Or.inl big
  right
  refine ⟨big,?_⟩
  have a : Y/3 ≤ (1-Y)^2*Y := by
    linarith only [big,jj,h.en,h.left,mul_le_mul_of_nonneg_left h.gz.le (sq_nonneg (1-Y))]
  have b := (mul_le_mul_iff_left₀ h.xn).mp (show (1:ℝ)/3*Y ≤ (1-Y)^2*Y by linarith only [a])
  by_contra! above
  have c := mul_self_le_mul_self (sub_nonneg.mpr h.yl.le)
    (show 1-Y ≤ 4/7 by linarith only [big,above])
  linarith only [b,c]

end
end ColoringVirtual

namespace ColoringVirtual
noncomputable section
open ColoringPin ColoringProjection ColoringHigh ColoringDiff Finset
variable {z E q j u X Y T d s t k m : ℝ} {n : ℕ} {R S U : Finset (Fin n)}
    {F : Finset (Finset (Fin n))}

lemma near (v : Limit z E j X Y T d)
    (a : Attack F R S U q z u)
    (qp : 0 < q) (qu : q < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y) (ut : u = j+1-T) :
    ((U ∩ S).card:ℝ)*z = j ∨ ((U ∩ S).card:ℝ)*z = j+z := by
  let k := ((U ∩ S).card:ℝ)*z
  have rp := mul_pos qp v.zp
  have rl : q*z < 1 := by
    linarith only [mul_lt_mul_of_pos_right qu v.zp,v.zp,v.toFrame.zl]
  have safe := (bd.step (R := R) v.zp (by linarith only [v.zp,v.toFrame.zl]) (v.allows rs)).2 q qp qu.le
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have r : Rec (insert R F) (q*z) W := rr
  obtain ⟨V,rv,pos,lack⟩ := a
  have b := readout rp rl r rv safe pos U
  dsimp only at b
  rw [mul_left_comm (S.card:ℝ) q z,mul_left_comm ((U ∩ S).card:ℝ) q z,st] at b
  have cap : q*(j+Y)+q*(T-j) ≤ 1 := by
    linarith only [qu,mul_le_mul_of_nonneg_left v.tu qp.le]
  have low : q*(T-j) < charge (insert S (insert R F)) V (q*z) (univ \ U) U := by
    rw [ut] at lack
    linarith only [qu,lack]
  obtain ⟨m,mn,mm⟩ := ColoringLoads.residual rp b.ks cap b.xn b.yn b.all
    b.dy b.dx b.pos b.act low
  have g1 : 0 < T-Y+z := by linarith only [v.gp]
  have g2 : T-Y+z < z := by linarith only [v.gz]
  apply ColoringLoads.near v.zp v.jg (show grid z k from ⟨_,rfl⟩) g1 g2 (div_nonneg mn qp.le)
  apply (mul_lt_mul_iff_right₀ (pow_pos qp 2)).mp
  have e : q*(m/q) = m := mul_div_cancel₀ _ qp.ne'
  have hh := mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr qu.le)) (sub_nonneg.mpr v.jt.le)
  have dd := mul_le_mul_of_nonneg_left v.dg (mul_nonneg (sq_nonneg q) v.zp.le)
  unfold cash at mm
  unfold k
  rw [← e] at mm
  linarith only [mm,hh,dd]


lemma partial_row (zp : 0 < z) (en : 0 ≤ E)
    (a : Attack F R S U q z u) (qp : 0 < q) (qu : q < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = s) (st : (S.card:ℝ)*z = t)
    (sz : 2*z ≤ s) (le : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (test : tests z E s t u) (lt : 1-u ≤ t) :
    ((U ∩ R).card:ℝ)*z+z ≤ s := by
  have sn : 0 ≤ s := by linarith only [zp,sz]
  have ok : Allows z E (1-u) S.card := by
    refine ⟨by linarith only [st,tu,ul],by linarith only [st,tu],
      by linarith only [st,lt,zp],?_⟩
    intro i hi
    let l := (i:ℝ)*z
    have g : grid z l := ⟨_,rfl⟩
    have ll := g.nonneg zp
    have gn : grid z 0 := ⟨0,by simp⟩
    have ls : l ≤ t := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) zp.le).trans_eq st
    have test₀ := test 0 l gn g ll sn ls (ls.trans tu)
    unfold chain at test₀
    have h : 0 ≤ (1-t+l)*(1-u+l)-l := by
      by_contra! bad
      linarith only [test₀,en,mul_neg_of_pos_of_neg (show 0 < 1-s by linarith only [le,tu,ul]) bad]
    rw [st]
    unfold l at test₀ h
    linarith only [test₀,mul_nonneg sn h]
  have rp := mul_pos qp zp
  have rl : q*z < 1 := by linarith only [sz,le,tu,ul,zp,mul_lt_mul_of_pos_right qu zp]
  have safe := (bd.step (R:=S) zp (by linarith only [sz,le,tu,ul,zp]) ok).2 q qp qu.le
  obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert S F) (q*z)
  have r : Rec (insert S F) (q*z) W := rr
  obtain ⟨V,rv,pos,lack⟩ := a.swap
  have b := readout rp rl r rv safe pos U
  by_cases sub : R ⊆ U
  · have h : R \ U = ∅ := sdiff_eq_empty_iff_subset.mpr sub
    have g := b.act
    have k := b.all
    rw [h,inter_eq_right.mpr sub] at g k
    have eq : charge (insert S F) W (q*z) (univ \ (U ∪ R)) ∅ = 0 := by simp [charge]
    have ce : cross (insert S F) W (q*z) (univ \ (U ∪ R)) ∅ (U \ R) = 0 := by simp [cross]
    rw [eq,ce] at g
    rw [eq] at k
    exfalso
    linarith only [g,k,lack,qu,mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr qu.le))
      (sub_nonneg.mpr ul.le)]
  apply jump zp ⟨R.card,rs.symm⟩ ⟨_,rfl⟩
  rw [← rs]
  apply mul_lt_mul_of_pos_right (Nat.cast_lt.mpr _) zp
  exact card_lt_card ⟨inter_subset_right,fun h => sub (h.trans inter_subset_left)⟩

end
end ColoringVirtual


namespace ColoringVirtual
noncomputable section
open ColoringPin ColoringHigh ColoringTerminalPlane
variable {z j X Y T E u s t p q v g : ℝ}

def miss (z s t u E p q v : ℝ) :=
  ∃ P Q V : ℝ, p ≤ P ∧ q ≤ Q ∧ v ≤ V ∧ P+Q+V < 1 ∧
    (p=0 → P=0) ∧ (q=0 → Q=0) ∧
    slack s t u E P Q V + 2*z*((1-P)*(P-p)+(1-Q)*(Q-q)+(1-V)*(V-v)) < 0

lemma miss.toFail (m : miss z s t u E p q v) (vp : 0 < v) :
    ColoringNominal.fail z s t u E p q v := by
  obtain ⟨P,Q,V,pp,qq,vv,sm,a,b,h⟩ := m
  exact ⟨P,Q,V,pp,qq,vv,sm,a,b,fun e => (vp.ne' e).elim,h⟩

lemma miss.shift (m : miss z s t u E p q v) (j : ℝ) :
    miss z (s-j) (t-j) (1-(1-u+j)) (E+j) p q v := by
  obtain ⟨P,Q,V,pp,qq,vv,sm,a,b,h⟩ := m
  refine ⟨P,Q,V,pp,qq,vv,sm,a,b,?_⟩
  unfold slack at *
  linarith only [h]

lemma miss.deficit (m : miss z s t u E p q v)
    (zp : 0 < z) (pn : 0 ≤ p) (qn : 0 ≤ q) (vn : 0 ≤ v) :
    ∃ P Q V, 0 ≤ P ∧ 0 ≤ Q ∧ v ≤ V ∧ P+Q+V < 1 ∧
    (1+P-Q-V)*(1-s)+(1+Q-P-V)*(1-t)+(1+V-P-Q)*(1-u)-(3-P-Q-V)*E <
        1-P^2-Q^2-V^2+2*P*Q*V := by
  obtain ⟨P,Q,V,pp,qq,vv,sm,_,_,h⟩ := m
  refine ⟨P,Q,V,pn.trans pp,qn.trans qq,vv,sm,?_⟩
  have a := mul_nonneg (show 0 ≤ 1-P by linarith only [sm,qn,qq,vn,vv]) (sub_nonneg.mpr pp)
  have b := mul_nonneg (show 0 ≤ 1-Q by linarith only [sm,pn,pp,vn,vv]) (sub_nonneg.mpr qq)
  have c := mul_nonneg (show 0 ≤ 1-V by linarith only [sm,pn,pp,qn,qq]) (sub_nonneg.mpr vv)
  unfold slack at h
  linarith only [h,mul_nonneg zp.le (add_nonneg (add_nonneg a b) c)]


def skewCost (z g : ℝ) :=
  slack (2*z) (3*z) (1-(2*z+g)) ((1-2*z)*(1-3*z)*(2*z+g)) 0 (2*z) (1-(2*z+g)-z)

lemma skewCost_pos (zp : 0 < z) (lo : 1 < 6*z) (hi : 5*z < 1)
    (gn : 0 ≤ g) (gu : g ≤ 1-5*z) : 0 ≤ skewCost z g := by
  have a : 0 ≤ skewCost z 0 := by
    have h : 0 ≤ 2-7*z-6*z^2 := by
      linarith only [hi,mul_le_mul_of_nonneg_left hi.le zp.le]
    unfold skewCost slack
    linarith only [mul_nonneg (sq_nonneg z) h]
  have b : 0 ≤ skewCost z (1-5*z) := by
    have h : 0 ≤ 36*z^3-51*z^2+14*z-1 := by
      linarith only [lo,hi,mul_nonneg (sq_nonneg (z-1/5))
        (show 0 ≤ z+2/5 by linarith only [zp]),mul_nonneg (sub_nonneg.mpr lo.le)
        (sub_nonneg.mpr hi.le)]
    unfold skewCost slack
    linarith only [mul_nonneg (show 0 ≤ 1-2*z by linarith only [hi]) h]
  have pos : 0 < 1-5*z := sub_pos.mpr hi
  apply (mul_le_mul_iff_right₀ pos).mp
  have c := mul_nonneg (mul_nonneg (show 0 ≤ 1-2*z by linarith only [hi])
    (show 0 ≤ 1-3*z by linarith only [hi]))
    (mul_nonneg pos.le (mul_nonneg gn (sub_nonneg.mpr gu)))
  unfold skewCost slack at a b ⊢
  linarith only [c,mul_nonneg (sub_nonneg.mpr gu) a,mul_nonneg gn b]

lemma skew_bottom (f : Frame z E 0 (2*z) (3*z) T)
    (lo : 1 < 6*z) (hi : 5*z < 1)
    (pg : grid z p) (qg : grid z q) (vn : 0 ≤ v)
    (balance : q+v = p+1-T+z) (bad : miss z (2*z) (3*z) (1-T) E p q v) : False := by
  have zp := f.zp
  have pn := pg.nonneg zp
  have qn := qg.nonneg zp
  obtain ⟨P,Q,V,pP,qQ,vV,sm,p0,_,neg⟩ := bad
  have a : p = 0 := by
    rcases pn.eq_or_lt with h|h
    · exact h.symm
    have l := jump zp pg (show grid z 0 from ⟨0,by simp⟩) h
    linarith only [balance,pP,qQ,vV,sm,l,lo,f.tu]
  have e := p0 a
  have b : 1-T+z ≤ Q+V := by linarith only [balance,qQ,vV,a]
  have c := skewCost_pos zp lo hi (g:=T-2*z) (by linarith only [f.gp]) (by linarith only [f.tu])
  rw [e,a] at neg
  unfold skewCost slack at c
  unfold slack at neg
  have a₁ := mul_nonneg (show 0 ≤ 1-Q by linarith only [sm,e,vn,vV]) (sub_nonneg.mpr qQ)
  have a₂ := mul_nonneg (show 0 ≤ 1-V by linarith only [sm,e,qn,qQ]) (sub_nonneg.mpr vV)
  linarith only [neg,c,mul_nonneg zp.le (add_nonneg a₁ a₂),
    sq_nonneg (Q-2*z),sq_nonneg (V-(1-T-z)),
    mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 3*z-T+E by linarith only [f.gz,f.en]),
    mul_nonneg (show 0 ≤ 2+T-z by linarith only [f.gp,zp]) (sub_nonneg.mpr f.left)]
end
end ColoringVirtual


namespace ColoringVirtual
open ColoringPin ColoringHigh ColoringProjection ColoringDiff Finset
noncomputable section
variable {z E ρ j u X Y T d s t k l h p q v : ℝ} {n : ℕ} {R S U : Finset (Fin n)}
    {F : Finset (Finset (Fin n))}

lemma two_off (a : Frame z E j X Y T)
    (hr : Attack F R S U ρ z u)
    (qp : 0 < ρ) (qu : ρ < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y) (ut : u=j+1-T)
    (kb : ((U ∩ S).card:ℝ)*z = j ∨ ((U ∩ S).card:ℝ)*z = j+z)
    (lb : X=Y → ((U ∩ R).card:ℝ)*z = j ∨ ((U ∩ R).card:ℝ)*z = j+z)
    (y2 : Y=2*z) : ((U ∩ S).card:ℝ)*z = j ∧ ((U ∩ R).card:ℝ)*z = j := by
  have x : X = Y := by linarith only [a.x2,a.xy,y2]
  have l := lb x
  subst X
  obtain ⟨d,v⟩ := ColoringPin.limit a
  exact ⟨kb.resolve_right (step_two v hr qp qu bd rs st ut · y2),
    l.resolve_right (step_two v hr.swap qp qu bd st rs ut · y2)⟩

lemma disjoint (f : Frame z E j Y Y T)
    (pn : 0 ≤ p) (qn : 0 ≤ q) (vn : 0 ≤ v)
    (solo : 1-T ≤ v) (bad : miss z Y Y (1-T) (E+j) p q v) : False := by
  obtain ⟨P,Q,V,np,nq,vv,tot,neg⟩ := bad.deficit f.zp pn qn vn
  have wn : 0 ≤ 1-V-P-Q := by linarith only [tot]
  have loss : 0 ≤ Y*(1-Y)-T/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr f.gz.le) (sub_nonneg.mpr f.yl.le),
      mul_nonneg f.xn.le (sub_nonneg.mpr f.tu)]
  have w := pow_le_pow_left₀ f.xn.le
    (show Y ≤ Y+T-(1-V) by linarith only [solo,vv]) 2
  linarith only [neg,w,sq_nonneg (P-Q),mul_nonneg f.tp.le loss,
    mul_nonneg (show 0 ≤ 1-V by linarith only [tot,np,nq]) (mul_nonneg np nq),
    mul_nonneg wn (mul_nonneg (mul_nonneg f.xn.le f.tp.le)
      (show 0 ≤ 2-Y by linarith only [f.yl])),
    mul_nonneg (show 0 ≤ 3-P-Q-V by linarith only [tot]) (sub_nonneg.mpr f.left)]


lemma skew (a : Frame z E j X (3*z) T) (lt : X < 3*z)
    (hr : Attack F R S U ρ z u)
    (qp : 0 < ρ) (qu : ρ < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+3*z) (ut : u=j+1-T)
    (kb : ((U ∩ S).card:ℝ)*z = j ∨ ((U ∩ S).card:ℝ)*z = j+z)
    (pg : grid z p) (qg : grid z q) (vn : 0 ≤ v)
    (hk : 0 ≤ h) (hk' : h ≤ ((U ∩ S).card:ℝ)*z)
    (dif : p-q = X-3*z+((U ∩ S).card:ℝ)*z-((U ∩ R).card:ℝ)*z)
    (sol : v = u-((U ∩ S).card:ℝ)*z-((U ∩ R).card:ℝ)*z+h)
    (bad : miss z X (3*z) (1-T) (E+j) p q v) : False := by
  have zp := a.zp
  have x : X = 2*z := by linarith only [a.x2,jump zp a.yg a.xg lt]
  have j0 : j = 0 := by linarith only [a.xj,x,a.jn]
  have lo : 1 < 6*z := (mul_lt_mul_iff_left₀ zp).mp
    (by linarith only [a.xb,x] : 1*z < 6*z*z)
  have hi : 5*z < 1 := by linarith only [a.gp,a.tu]
  subst X j
  rcases kb with k0|k1
  · rw [add_zero] at bad
    exact skew_bottom a lo hi pg qg vn
      (by linarith only [dif,sol,hk,hk',k0,ut]) bad
  obtain ⟨d,f⟩ := ColoringPin.limit a
  have bill := floor_test f hr qp qu bd rs st ut k1
  have lb : 0 ≤ (1-3*z)*(T-2*z) := mul_nonneg
    (by linarith only [hi]) (by linarith only [a.gp])
  linarith only [bill,lb,f.dw,mul_nonneg zp.le (sub_nonneg.mpr hi.le)]


lemma narrow (a : Frame z E j X Y T) (hi : Y < 4*z)
    (hr : Attack F R S U ρ z u)
    (qp : 0 < ρ) (qu : ρ < 1) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z = j+X) (st : (S.card:ℝ)*z = j+Y) (ut : u=j+1-T)
    (kb : ((U ∩ S).card:ℝ)*z = j ∨ ((U ∩ S).card:ℝ)*z = j+z)
    (lb : X=Y → ((U ∩ R).card:ℝ)*z = j ∨ ((U ∩ R).card:ℝ)*z = j+z)
    (pg : grid z p) (qg : grid z q) (vn : 0 ≤ v) (vm : X=Y → z ≤ v)
    (dif : p-q = X-Y+((U ∩ S).card:ℝ)*z-((U ∩ R).card:ℝ)*z)
    (sol : v = u-((U ∩ S).card:ℝ)*z-((U ∩ R).card:ℝ)*z+((core R S U).card:ℝ)*z)
    (bad : miss z X Y (1-T) (E+j) p q v) : False := by
  have zp := a.zp
  have hp : 0 ≤ ((core R S U).card:ℝ)*z := by positivity
  have hk := ((ColoringShort.counts R S U z).2.2 zp.le).1
  rcases ColoringShort.two_or_three zp a.yg a.yz hi with eq|eq
  · have x : X=Y := by linarith only [eq,a.xy,a.x2]
    obtain ⟨k,l⟩ := two_off a hr qp qu bd rs st ut kb lb eq
    rw [x] at a bad
    exact disjoint a (pg.nonneg zp) (qg.nonneg zp) vn
      (by linarith only [sol,k,l,ut,a.xj,eq,hp]) bad
  subst Y
  rcases a.xy.eq_or_lt with x|x
  · have kl := lb x
    have pos := zp.trans_le (vm x)
    subst X
    obtain ⟨us,ur,none,jj⟩ := ColoringShort.three a pg qg
      (show grid z (((U ∩ S).card:ℝ)*z) from ⟨_,rfl⟩)
      (show grid z (((U ∩ R).card:ℝ)*z) from ⟨_,rfl⟩)
      ⟨_,rfl⟩ kb kl hk (by linarith only [dif]) (by linarith only [sol,ut]) (bad.toFail pos)
    exact equal_rows a hr bd qp qu rs st ut us ur none jj (Or.inr rfl)
  exact skew a x hr qp qu bd rs st ut kb pg qg vn hp hk dif sol bad
end
end ColoringVirtual


namespace ColoringVirtual
noncomputable section
open ColoringPin ColoringHigh ColoringProjection ColoringDiff Finset
variable {z E ρ j u X Y T d s t k l h p q v : ℝ} {n : ℕ} {R S U : Finset (Fin n)}
    {F : Finset (Finset (Fin n))}

lemma sizeSolo (R S U : Finset (Fin n)) (zp : 0 < z) :
    ((solo R S U).card:ℝ)*z + ((U ∩ R).card:ℝ)*z ≤ (R.card:ℝ)*z := by
  rw [← add_mul,← Nat.cast_add,← card_union_of_disjoint
    (show Disjoint (solo R S U) (U ∩ R) by simp [solo,disjoint_left]; tauto)]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card _)) zp.le
  exact union_subset sdiff_subset inter_subset_right

set_option maxHeartbeats 2400000 in
lemma impossible (zp : 0 < z) (bd : Strong F z E)
    (qp : 0 < ρ) (qu : ρ < 1) (a : Attack F R S U ρ z u)
    (rs : (R.card:ℝ)*z = s) (st : (S.card:ℝ)*z = t)
    (sz : 2*z ≤ s) (le : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (test : tests z E s t u) (gj : grid z j) (sj : j+z ≤ s)
    (tl : 1-z < (1-t+j)+(1-u+j)) (th : (1-t+j)+(1-u+j) < 1)
    (gap : 1-s+j+(1-t+j)*(1-u+j) < 1-z)
    (edge : 1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z))) :
    False := by
  have en := bd.1
  have gs : grid z s := ⟨_,rs.symm⟩
  have gt : grid z t := ⟨_,st.symm⟩
  have f := frame zp en gs gt le tu ul test gj sj tl th gap edge
  have ra : (R.card:ℝ)*z = j+(s-j) := by linarith only [rs]
  have sa : (S.card:ℝ)*z = j+(t-j) := by linarith only [st]
  have ua : u = j+1-(1-u+j) := by ring
  obtain ⟨d,v⟩ := ColoringPin.limit f
  let k := ((U ∩ S).card:ℝ)*z
  let l := ((U ∩ R).card:ℝ)*z
  let h := ((core R S U).card:ℝ)*z
  let p := ((solo R S U).card:ℝ)*z
  let b := ((solo S R U).card:ℝ)*z
  let w := hole n z u R S U
  have hn : 0 ≤ h := (show grid z h from ⟨_,rfl⟩).nonneg zp
  have pg : grid z p := ⟨_,rfl⟩
  have bg : grid z b := ⟨_,rfl⟩
  have sol : w = u-k-l+h := identity _ _ _ _ _
  have dif : p-b = (s-j)-(t-j)+k-l := by
    unfold p b k l
    linarith only [(ColoringShort.counts R S U z).1,rs,st]
  have kb : k=j ∨ k=j+z := near v a qp qu bd ra sa ua
  have lb : s-j=t-j → l=j ∨ l=j+z := by
    intro e
    rw [e] at v ra
    exact near v a.swap qp qu bd sa ra ua
  have kj : j ≤ k ∧ k ≤ j+z := by rcases kb with e|e <;> constructor <;> linarith only [e,zp]
  have lj : s-j=t-j → l ≤ j+z := by
    intro e
    rcases lb e with l'|l' <;> linarith only [l',zp]
  have least := partial_row zp en a qp qu bd rs st sz le tu ul test
    (by linarith only [th,gj.nonneg zp])


  have pl : p+l ≤ s := (sizeSolo R S U zp).trans_eq rs
  have bk : b+k ≤ t := (sizeSolo S R U zp).trans_eq st
  have small := two_off f a qp qu bd ra sa ua kb lb
  obtain ⟨wn,wm,tiny⟩ := width f (show s = j+(s-j) by ring) (show t = j+(t-j) by ring)
    ua kj.2 least lj small hn sol pg pl bk kj.1
  have f1 : (1-t)*(1-u) ≤ s := by
    have jn := gj.nonneg zp
    linarith only [gap,jn,mul_nonneg (sub_nonneg.mpr (tu.trans_lt ul).le) jn,
      mul_nonneg (sub_nonneg.mpr ul.le) jn,sq_nonneg j,zp]
  have miss₀ : miss z s t u E p b w := by
    obtain ⟨V,rv,pos,lack⟩ := a
    simp only [← rs,← st] at sz le tu test f1
    obtain ⟨P,Q,Z,pp,qq,vv,tot,_,a1,a2,neg⟩ :=
      coloring_profile_projection_virtual qp qu rv pos lack zp bd.safe sz le tu ul f1 test tiny
    refine ⟨P,Q,Z,pp,qq,vv,tot,a1,a2,?_⟩
    rw [← rs,← st]
    unfold ColoringTerminalPlane.slack p b w hole
    linarith only [neg]
  rcases le_or_gt (4*z) (t-j) with big|low
  · obtain ⟨P,Q,Z,pn,qn,vv,sm,neg⟩ := miss₀.deficit zp (pg.nonneg zp) (bg.nonneg zp) wn
    obtain ⟨e,yh,_,vs⟩ :=
      ColoringResidual.narrow zp gs gt le tu test gj sj tl th gap edge big pn qn (wn.trans vv) sm.le neg
    have eq : s-j=t-j := by rw [e]
    have h₁ : ((solo U R S).card:ℝ)*z ≤ (U.card:ℝ)*z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) zp.le
    have h₂ : ((solo U R S).card:ℝ)*z < (U.card:ℝ)*z-t+z := by
      unfold w hole at vv
      linarith only [vv,vs]
    have ug : grid z ((U.card:ℝ)*z-((solo U R S).card:ℝ)*z) :=
      cutGrid zp ⟨U.card,rfl⟩ ⟨(solo U R S).card,rfl⟩ h₁
    have fit : t ≤ (U.card:ℝ)*z-((solo U R S).card:ℝ)*z := by
      by_contra! lt
      linarith only [jump zp gt ug lt,h₂]
    have count : (U.card:ℝ)*z = ((solo U R S).card:ℝ)*z+k+l-h :=
      ColoringResidual.card_identity R S U z
    have lb' := lj eq
    have jt : t=2*(j+z) := by linarith only [count,fit,hn,kj.2,lb',f.xj,e]
    have us : k=j+z := by linarith only [count,fit,hn,jt,lb',kj.2]
    have ur : l=j+z := by linarith only [count,fit,hn,jt,us,lb']
    have none : h=0 := by linarith only [count,fit,hn,jt,us,ur]
    rw [eq] at f ra
    exact equal_rows f a bd qp qu ra sa ua us ur none (by linarith only [jt]) (Or.inl ⟨big,yh.le⟩)
  exact narrow f low a qp qu bd ra sa ua kb lb pg bg wn wm dif sol (miss₀.shift j)


open Filter Topology ColoringScan

lemma continuous_rec {W : ℝ → Finset (Fin n) → ℝ} {V : Finset (Fin n) → ℝ}
    (w : ∀ q, Rec F (q*z) (W q)) (v : Rec F z V) (A : Finset (Fin n)) :
    Tendsto (fun q => W q A) (𝓝[<] (1:ℝ)) (𝓝 (V A)) := by
  have id' : Tendsto (fun q : ℝ => q) (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have t : Tendsto (fun q => q*z) (𝓝[<] (1:ℝ)) (𝓝 z) := by
    simpa only [one_mul] using id'.mul (tendsto_const_nhds (x:=z))
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,v.1,show (fun q => W q ∅) = (fun _ => (1:ℝ)) from funext (fun q => (w q).1)]
      exact tendsto_const_nhds
    let B := A.erase x
    have ba : B ⊂ A := erase_ssubset hx
    have xb : x ∉ B := notMem_erase _ _
    have eq : insert x B = A := insert_erase hx
    have b := ih B ba
    have c := ih (B \ N F x) (Finset.ssubset_of_subset_of_ssubset sdiff_subset ba)
    rw [← eq,v.2 B x xb,show (fun q => W q (insert x B)) =
        (fun q => W q B - q*z * W q (B \ N F x)) from funext fun q => (w q).2 B x xb]
    exact b.sub (t.mul c)

lemma close (pos : ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ W, Rec F (q*z) W → ∀ G, 0 < W G)
    (all : ∀ q : ℝ, 0 < q → q < 1 → Safe F (q*z) (1-q*u)) :
    Safe F z (1-u) := by
  intro V v G
  have e : 0 < V G := pos 1 zero_lt_one le_rfl V (by rwa [one_mul]) G
  refine ⟨e,?_⟩
  have rows (q : ℝ) : ∃ W, Rec F (q*z) W := by
    obtain ⟨W,_,r⟩ := coloring_profile_indep_recurrence F (q*z)
    exact ⟨W,r⟩
  choose W w using rows
  have id' : Tendsto (fun q : ℝ => q) (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have t : Tendsto (fun q => q*z) (𝓝[<] (1:ℝ)) (𝓝 z) := by
    simpa only [one_mul] using id'.mul (tendsto_const_nhds (x:=z))
  have h : Tendsto (fun q => 1-q*u) (𝓝[<] (1:ℝ)) (𝓝 (1-u)) := by
    simpa only [one_mul] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (id'.mul (tendsto_const_nhds (x:=u)))
  have c : Tendsto (fun q => charge F (W q) (q*z) G (univ \ G))
      (𝓝[<] (1:ℝ)) (𝓝 (charge F V z G (univ \ G))) := by
    exact t.mul (tendsto_finsetSum (univ \ G) fun i _ =>
      ((continuous_rec w v (G \ N F i)).div (continuous_rec w v G) e.ne').sub
        (tendsto_const_nhds (x:=(1:ℝ))))
  apply le_of_tendsto_of_tendsto c h
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with q hq
  exact (all q hq.1 hq.2 _ (w q) G).2
end
end ColoringVirtual



open ColoringVirtual Finset ColoringHigh ColoringProjection ColoringDiff in
theorem coloring_profile_projection_free_window {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S : Finset (Fin n)} {z E j u : ℝ}
    (zp : 0 < z) (bd : Strong F z E) (gj : grid z j) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    2*z ≤ s → s ≤ t → t ≤ u → u < 1 → tests z E s t u →
    j+z ≤ s → 1-z < (1-t+j)+(1-u+j) → (1-t+j)+(1-u+j) < 1 →
    1-s+j+(1-t+j)*(1-u+j) < 1-z →
    1 < 1-s+(j+z)+(1-t+(j+z))*(1-u+(j+z)) →
    Safe (insert S (insert R F)) z (1-u) := by
  intro s t sz st tu ul test sj tl th gap edge
  have en := bd.1
  have f := ColoringPin.frame zp en ⟨R.card,rfl⟩ ⟨S.card,rfl⟩ st tu ul test gj sj tl th gap edge
  obtain ⟨d,v⟩ := ColoringPin.limit f
  have a := bd.step (R:=R) zp (by linarith only [sz,st,tu,ul,zp]) (v.allows (show s=j+(s-j) by ring))
  have pos (q : ℝ) (qp : 0 < q) (qu : q ≤ 1) (V : Finset (Fin n) → ℝ)
      (rv : Rec (insert S (insert R F)) (q*z) V) (G : Finset (Fin n)) :
      0 < V G := by
    have rp := mul_pos qp zp
    have rl : q*z < 1 := by
      linarith only [mul_le_mul_of_nonneg_right qu zp.le,sz,st,tu,ul]
    have safe := a.2 q qp qu
    obtain ⟨W,_,rr⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
    have r : Rec (insert R F) (q*z) W := rr
    apply ColoringPin.positive rp r rv safe _ G
    rw [mul_left_comm (S.card:ℝ) q z]
    have hu : ColoringPin.cash z j (t-j) (1-u+j) d < 1-t := by
      linarith only [v.upper,tu]
    change q^2*ColoringPin.cash z j (t-j) (1-u+j) d < 1-q*t
    linarith only [mul_lt_mul_of_pos_left hu qp,qu,
      mul_le_mul_of_nonneg_right qu (mul_pos qp v.lower).le]
  apply ColoringVirtual.close pos
  intro q qp qu V rv G
  have ps := pos q qp qu.le V rv
  refine ⟨ps G,?_⟩
  by_contra! lack
  have atk : ColoringVirtual.Attack F R S (univ \ G) q z u := by
    refine ⟨V,rv,ps,?_⟩
    rw [show univ \ (univ \ G) = G by ext; simp]
    exact lack
  exact ColoringVirtual.impossible zp bd qp qu atk rfl rfl sz st tu ul test gj sj tl th gap edge



namespace ColoringVirtual
open ColoringProjection ColoringDiff ColoringPin ColoringHigh Finset
noncomputable section
variable {n : ℕ} {F : Finset (Finset (Fin n))} {R S U : Finset (Fin n)}
  {z s t u m E B P Q V p q v : ℝ}

lemma contact_sizes (zp : 0 < z) (en : 0 ≤ E) (gs : grid z s) (sz : 2*z ≤ s)
    (st : s ≤ t) (tu : t ≤ u) (ul : u < 1) (gm : grid z m) (ms : m ≤ s)
    (above : 1 ≤ (1-t+m)+(1-u+m)) (below : 1-s+m+(1-t+m)*(1-u+m) ≤ 1)
    (test : E+m ≤ (1-s+m)*(1-t+m)*(1-u+m)) :
    (1-t)*(1-u) ≤ s ∧ s+E+z ≤ 1 := by
  have mn := gm.nonneg zp
  have tn := sub_nonneg.mpr (tu.trans_lt ul).le
  have un := sub_nonneg.mpr ul.le
  constructor
  · linarith only [mn,below,mul_nonneg tn mn,mul_nonneg un mn,sq_nonneg m]
  let X := s-m
  have xl : X ≤ 1/2 := by unfold X; linarith only [st,tu,above]
  have pos : 0 < X := by
    unfold X
    linarith only [below, mul_pos (show 0 < 1-t+m by linarith only [tu,ul,mn])
      (show 0 < 1-u+m by linarith only [ul,mn])]
  have a : E+m ≤ (1-X)*X := by
    have b := mul_le_mul_of_nonneg_left (show (1-t+m)*(1-u+m) ≤ X by
      unfold X; linarith only [below]) (show 0 ≤ 1-X by linarith only [xl])
    unfold X at *
    linarith only [test,b]
  have small : m < X := by linarith only [a,en,sq_pos_of_pos pos]
  have xg : grid z X := cutGrid zp gs gm ms
  have xz := jump zp xg gm small
  have zz : 2*z ≤ X := by
    rcases mn.eq_or_lt with e|e
    · unfold X; linarith only [sz,e]
    linarith only [xz,jump zp gm ⟨0,by simp⟩ e]
  have r : X+(1-X)*X+z ≤ 1 := by
    linarith only [xl,zz,sq_nonneg (X-1/2)]
  unfold X at a r
  linarith only [a,r]

lemma short_virtual (zp : 0 < z) (rs : (R.card:ℝ)*z=s) (st : (S.card:ℝ)*z=t)
    (tu : t ≤ u) (small : s+E+z ≤ 1) (w : hole n z u R S U < z) :
    ((solo R S U).card:ℝ)*z+((solo S R U).card:ℝ)*z+hole n z u R S U+E < 1 := by
  have h := identity R S U z u
  have hn : 0 ≤ ((core R S U).card:ℝ)*z := by positivity
  have big : t < ((U ∩ S).card:ℝ)*z+((U ∩ R).card:ℝ)*z+z := by
    linarith only [tu,w,h,hn]
  have hi := jump zp (((show grid z (((U ∩ S).card:ℝ)*z) from ⟨_,rfl⟩).add
    ⟨(U ∩ R).card,rfl⟩).add ⟨1,by simp⟩) ⟨S.card,st.symm⟩ big
  linarith only [hi,sizeSolo R S U zp,sizeSolo S R U zp,w,small,rs,st]

set_option maxHeartbeats 1200000 in
lemma charge_contact (zp : 0 < z) (ue : u+E < 1)
    (pn : 0 ≤ p) (qn : 0 ≤ q) (pp : p ≤ P) (qq : q ≤ Q) (vv : v ≤ V)
    (sm : P+Q+V < 1) (other : 0 ≤ 1+V-P-Q)
    (st : s ≤ t) (tu : t ≤ u)
    (above : 1 ≤ (1-t+m)+(1-u+m)) (below : 1-s+m+(1-t+m)*(1-u+m) ≤ 1)
    (test : E+m ≤ (1-s+m)*(1-t+m)*(1-u+m)) :
    1-P^2-Q^2-V^2+2*P*Q*V ≤ 2*z*((1-P)*(P-p)+(1-Q)*(Q-q)+(1-V)*(V-v))+
      (1+P-Q-V)*(1-s)+(1+Q-P-V)*(1-t)+(1+V-P-Q)*(1-u)-(3-P-Q-V)*E := by
  have pos := pn.trans pp
  have qos := qn.trans qq
  have a := mul_nonneg (show 0 ≤ 1-P by linarith only [sm,other,qos]) (sub_nonneg.mpr pp)
  have b := mul_nonneg (show 0 ≤ 1-Q by linarith only [sm,other,pos]) (sub_nonneg.mpr qq)
  have c := mul_nonneg (show 0 ≤ 1-V by linarith only [sm,pos,qos]) (sub_nonneg.mpr vv)
  have d := mul_nonneg zp.le (add_nonneg (add_nonneg a b) c)
  rcases le_total 0 V with vn|neg
  · linarith only [d,ColoringLow.funds pos qos vn sm.le st tu above below test]
  have lo := ColoringLow.funds pos qos (le_refl (0:ℝ))
    (by linarith only [other,neg]) st tu above below test
  linarith only [lo,d,sq_nonneg V,mul_nonneg (neg_nonneg.mpr neg)
    (show 0 ≤ 1-s-t+u-E+2*P*Q by linarith only [st,tu,ue,mul_nonneg pos qos])]

lemma contact_attack (zp : 0 < z) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z=s) (rt : (S.card:ℝ)*z=t)
    (sz : 2*z ≤ s) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1) (test : tests z E s t u)
    (gm : grid z m) (ms : m ≤ s)
    (above : 1 ≤ (1-t+m)+(1-u+m)) (below : 1-s+m+(1-t+m)*(1-u+m) ≤ 1)
    {ρ : ℝ} (qp : 0 < ρ) (ql : ρ < 1) (a : Attack F R S U ρ z u) : False := by
  have diag := test m m gm gm le_rfl ms (ms.trans st) ((ms.trans st).trans tu)
  unfold chain at diag
  have lim : E+m ≤ (1-s+m)*(1-t+m)*(1-u+m) := by linarith only [diag]
  have ue := (margins zp sz st tu ul bd.1 test).1
  obtain ⟨f1,short⟩ := contact_sizes zp bd.1 ⟨R.card,rs.symm⟩ sz st tu ul gm ms above below lim
  have tiny := short_virtual (U:=U) zp rs rt tu short
  obtain ⟨W,r,pos,lack⟩ := a
  simp only [← rs,← rt] at sz st tu test f1
  obtain ⟨P,Q,V,pp,qq,vv,sm,other,_,_,neg⟩ :=
    coloring_profile_projection_virtual qp ql r pos lack zp bd.safe sz st tu ul f1 test tiny
  rw [← rs,← rt] at below lim
  rw [← rt] at above
  exact neg.not_ge (charge_contact zp ue (by positivity) (by positivity) pp qq vv sm other
    st tu above below lim)

end
end ColoringVirtual


namespace ColoringVirtual
noncomputable section
open ColoringPin ColoringProjection ColoringDiff ColoringHigh ColoringCritical Finset
variable {n : ℕ} {F : Finset (Finset (Fin n))} {R S : Finset (Fin n)}
    {z E s t u B q : ℝ}

lemma first_cap (zp : 0 < z) (rs : (R.card:ℝ)*z=s) (sl : s < 1)
    (cap : E ≤ (1-s)*(s+z)) (b : B ≤ 1-s)
    (small : ∀ i : ℝ, grid z i → i ≤ s → E+i ≤ (1-s+i)*(B+i)) :
    Allows z E (min B (s+z)) R.card := by
  refine ⟨rs.trans_lt sl,?_,by rw [rs]; exact min_le_right _ _,?_⟩
  · rw [rs]
    linarith only [b,min_le_left B (s+z)]
  intro i hi
  have g : grid z ((i:ℝ)*z) := ⟨i,rfl⟩
  have le := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) zp.le).trans_eq rs
  rw [rs]
  rcases le_total B (s+z) with a|a
  · rw [min_eq_left a]
    linarith only [small _ g le]
  rw [min_eq_right a]
  linarith only [cap,mul_nonneg (g.nonneg zp) zp.le,sq_nonneg ((i:ℝ)*z)]

lemma unit_case (zp : 0 < z) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z=s) (rt : (S.card:ℝ)*z=t)
    (sz : 2*z ≤ s) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (cap : E ≤ (1-s)*(s+z)) (fin : 1-u ≤ t+z)
    (unit : UnitSlope z E s t u) :
    Safe (insert S (insert R F)) z (1-u) := by
  have tl := tu.trans_lt ul
  have sl := st.trans_lt tl
  have zl : z < 1 := by linarith only [sl,sz]
  obtain ⟨B,l,k⟩ := unit
  have ub := k 0 ⟨0,by simp⟩ (by linarith only [st,sz,zp])
  have b : B ≤ 1-s := by
    linarith only [ub,st,mul_nonneg (sub_nonneg.mpr tl.le)
      (show 0 ≤ u by linarith only [tu,st,sz,zp])]
  have first := bd.step zp zl (first_cap zp rs sl cap b l)
  have second : Allows z (min B (s+z)) (1-u) S.card := by
    refine ⟨rt.trans_lt tl,by linarith only [rt,tu],by rwa [rt],?_⟩
    intro i hi
    have le := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) zp.le).trans_eq rt
    rw [rt]
    linarith only [min_le_left B (s+z),k _ ⟨i,rfl⟩ le]
  exact (first.step (R:=S) zp zl second).safe

lemma below_second (zp : 0 < z) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z=s) (rt : (S.card:ℝ)*z=t)
    (sz : 2*z ≤ s) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (cap : E ≤ (1-s)*(s+z)) (test : tests z E s t u) :
    ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ W, Rec (insert S (insert R F)) (q*z) W → ∀ G, 0 < W G := by
  have ue := (margins zp sz st tu ul bd.1 test).1
  have tl := tu.trans_lt ul
  have sl := st.trans_lt tl
  have zl : z < 1 := by linarith only [sl,sz]
  let B := max E ((1-u)*(1-z))
  have b : B < 1-t := by
    unfold B
    exact max_lt (by linarith only [ue,tu])
      (by linarith only [tu,mul_pos (sub_pos.mpr ul) zp])
  have small (i : ℝ) (g : grid z i) (le : i ≤ s) :
      E+i ≤ (1-s+i)*(B+i) := by
    have ip := g.nonneg zp
    have inc : 0 ≤ 1-s+i := by linarith only [ip,sl]
    rcases (le.trans st).eq_or_lt with eq|lt
    · rw [show s=i by linarith only [eq,le,st],sub_add_cancel]
      unfold B
      linarith only [le_max_left E ((1-u)*(1-z))]
    have iz := jump zp ⟨S.card,rt.symm⟩ g lt
    have disc : (1-t+i)*(1-u+i) - i ≤ B := by
      unfold B
      linarith only [le_max_right E ((1-u)*(1-z)),mul_nonneg
        (sub_nonneg.mpr ul.le) (show 0 ≤ t-i-z by linarith only [iz]),
        mul_nonneg ip (sub_nonneg.mpr lt.le)]
    have d := test i i g g le_rfl le lt.le (lt.le.trans tu)
    unfold chain at d
    linarith only [d,mul_le_mul_of_nonneg_left disc inc]
  have strong := bd.step (R:=R) zp zl
    (first_cap zp rs sl cap (by linarith only [st,b]) small)
  intro q qp qu W r G
  obtain ⟨V,_,v⟩ := coloring_profile_indep_recurrence (insert R F) (q*z)
  have recV : Rec (insert R F) (q*z) V := v
  apply ColoringPin.positive (mul_pos qp zp) recV r (strong.2 q qp qu) _ G
  have q2 : q^2 ≤ q := by nlinarith
  rw [mul_left_comm (S.card:ℝ) q z,rt]
  linarith only [qu,mul_le_mul_of_nonneg_right q2 strong.1,
    mul_lt_mul_of_pos_left (lt_of_le_of_lt (min_le_left B (s+z)) b) qp]

lemma combine (zp : 0 < z) (bd : Strong F z E)
    (rs : (R.card:ℝ)*z=s) (rt : (S.card:ℝ)*z=t)
    (sz : 2*z ≤ s) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (cap : E ≤ (1-s)*(s+z)) (fin : UnitSlope z E s t u → 1-u ≤ t+z) (test : tests z E s t u) :
    Safe (insert S (insert R F)) z (1-u) := by
  by_cases ok : UnitSlope z E s t u
  · exact unit_case zp bd rs rt sz st tu ul cap (fin ok) ok
  by_contra bad
  have miss (m : ℝ) (gm : grid z m) (ms : m ≤ s)
      (above : 1 ≤ (1-t+m)+(1-u+m)) (below : 1-s+m+(1-t+m)*(1-u+m) ≤ 1) : False := by
    have pos := below_second zp bd rs rt sz st tu ul cap test
    apply bad
    apply close pos
    intro ρ qp qu W r G
    have ps := pos ρ qp qu.le W r
    refine ⟨ps G,?_⟩
    by_contra! lack
    apply contact_attack (U:=univ \ G) zp bd rs rt sz st tu ul test gm ms above below qp qu
    refine ⟨W,r,ps,?_⟩
    rw [show univ \ (univ \ G) = G by ext; simp]
    exact lack
  obtain ⟨j,gj,sj,tl,th,gap,edge,_⟩ :=
    singleton_gap zp st tu ul ⟨R.card,rs.symm⟩ ⟨S.card,rt.symm⟩ test ok miss
  subst s
  subst t
  exact bad (coloring_profile_projection_free_window zp bd gj sz st tu ul test sj tl th gap edge)

end
end ColoringVirtual


namespace ColoringVirtual
open ColoringProjection ColoringHigh ColoringCritical ColoringPin
noncomputable section
variable {s t u z E i j : ℝ}

lemma caps (zp : 0 < z) (st : s ≤ t) (tu : t ≤ u) (ul : u < 1)
    (test : tests z E s t u) (gi : grid z i) (gj : grid z j)
    (pos : z ≤ i) (ij : i ≤ j) (is : i ≤ s) (jt : j ≤ t)
    (tight : E = chain s t u i j) :
    E ≤ (1-s)*(s+z) ∧ (UnitSlope z E s t u → 1-u ≤ t+z) := by
  have ip := gi.nonneg zp
  have ju := jt.trans tu
  have sn := ip.trans is
  have sl := st.trans_lt (tu.trans_lt ul)
  have gz : grid z z := ⟨1,by simp⟩
  have d := test (i-z) j (cutGrid zp gi gz pos) gj (by linarith only [ij,zp])
    (by linarith only [is,zp]) jt ju
  have zero := test 0 j ⟨0,by simp⟩ gj (gj.nonneg zp) sn jt ju
  unfold chain at tight d zero
  constructor
  · have b : (1-t+j)*(1-u+j)-j ≤ s-2*i+z := by
      apply (mul_le_mul_iff_right₀ zp).mp
      linarith only [d,tight]
    linarith only [zero,mul_le_mul_of_nonneg_left
      (show (1-t+j)*(1-u+j)-j ≤ s+z by linarith only [b,ip]) (sub_nonneg.mpr sl.le)]
  rintro ⟨B,h1,h2⟩
  have first := h1 i gi is
  have old := h2 (j-z) (cutGrid zp gj gz (pos.trans ij)) (by linarith only [jt,zp])
  have b : (1-t+j)*(1-u+j)-j ≤ B := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1-s+i by linarith only [sl,ip])).mp
    linarith only [first,tight]
  apply (mul_le_mul_iff_right₀ zp).mp
  linarith only [old,b,mul_nonneg zp.le (gj.nonneg zp)]

end
end ColoringVirtual


namespace ColoringVirtual
open ColoringProjection Finset

lemma Strong.lower {n : ℕ} {F : Finset (Finset (Fin n))} {R : Finset (Fin n)} {z E r : ℝ}
    (bd : Strong F z E)
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph (insert R F)) r)
    (zp : 0 < z) (target : E ≤ 1 - (R.card:ℝ)*z) : z ≤ r := by
  by_contra! lt
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have qb : q < 1 := (div_lt_one zp).mpr lt
  have eq : q*z = r := div_mul_cancel₀ _ zp.ne'
  have b := bd.2 q qp qb.le
  rw [eq] at b
  obtain ⟨W,_,hw⟩ := coloring_profile_indep_recurrence F r
  obtain ⟨V,ev,hv⟩ := coloring_profile_indep_recurrence (insert R F) r
  have rw' : Rec F r W := hw
  have rv : Rec (insert R F) r V := hv
  have zero : V univ = 0 := ev.trans hr.2.1
  have f : q^2*E < 1-(R.card:ℝ)*r := by
    rw [← eq]
    have qq : q^2 ≤ q := by nlinarith
    linarith only [qb,mul_le_mul_of_nonneg_right qq bd.1,
      mul_le_mul_of_nonneg_left target qp.le]
  exact (ColoringPin.positive hr.1 rw' rv b f univ).ne' zero

end ColoringVirtual

open Finset ColoringHigh ColoringProjection in
theorem coloring_profile_projection_paired {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S : Finset (Fin n)} {z E L : ℝ} (zp : 0 < z) (safe : Safe F z E) :
    let s := (R.card:ℝ)*z
    let t := (S.card:ℝ)*z
    2*z ≤ s → s ≤ t → t+L ≤ 1 → 0 < L →
    E ≤ (1-s)*(s+z) → (ColoringCritical.UnitSlope z E s t (1-L) → L ≤ t+z) →
    tests z E s t (1-L) →
    Safe (insert S (insert R F)) z L := by
  intro s t sz st tu lp cap fin test
  have zl : z < 1 := by linarith only [sz,st,tu,lp]
  have a := ColoringVirtual.combine (R:=R) (S:=S) (s:=s) (t:=t) (u:=1-L)
    zp (ColoringVirtual.Strong.of_safe zp zl safe) rfl rfl sz st (by linarith only [tu])
    (by linarith only [lp]) cap (by intro h; linarith only [fin h]) test
  rwa [sub_sub_cancel] at a
