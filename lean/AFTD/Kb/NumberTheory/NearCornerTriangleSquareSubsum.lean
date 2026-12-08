import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.PrimitiveTrianglePositiveLatticeRepresentatives
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ell

/-!
# near_corner_triangle_square_subsum

Topic: elementary_number_theory   Node: 312d13f6d666

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

For the displayed normalized primitive positive corner triangle with st<2m, every square point outside the first two anchors’ lattice is a subsum of the triangle atom with strictly intermediate third count.
-/

private theorem near_corner_triangle_lift_nonnegative
    (m s t x y u v w : ℤ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hsm : s < m) (ht : 1 ≤ t)
    (hst : s+t ≤ 2*m) (hcost : s*t < 2*m) (hw : 0 < w)
    (hx : -m ≤ x ∧ x ≤ m) (hy : -m ≤ y ∧ y ≤ m)
    (he : m*(2*m-s)*u=w*(m*(s+t)-s*t)+x*(m-s)+m*y)
    (hf : m*(2*m-s)*v=w*(m*(2*m-t))+m*(y-x)) :
    0 ≤ u ∧ 0 ≤ v := by
  let D := m*(2*m-s)
  let R := m*(s+t)-s*t
  let S := m*(2*m-t)
  have dp : 0 < D := mul_pos (by omega) (by omega)
  have rp : 0 < R := by
    dsimp [R]; nlinarith only [mul_pos (show 0 < m by omega) (show 0 < s by omega),
      mul_pos (show 0 < t by omega) (show 0 < m-s by omega)]
  have sp : 0 < S := mul_pos (by omega) (by omega)
  change D*u=w*R+x*(m-s)+m*y at he
  change D*v=w*S+m*(y-x) at hf
  have e1 := mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ m-s by omega)
  have e2 := mul_le_mul_of_nonneg_left hy.1 (show 0 ≤ m by omega)
  have ell : -D ≤ x*(m-s)+m*y := by dsimp [D]; nlinarith only [e1,e2]
  have uu : 0 ≤ u := by
    by_contra! neg
    have p := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) dp.le
    nlinarith only [p,he,ell,mul_pos hw rp]
  refine ⟨uu,?_⟩
  by_contra! neg
  have vv := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega) dp.le
  have wS := mul_le_mul_of_nonneg_right (show 1 ≤ w by omega) sp.le
  have sS : m*s ≤ S := mul_le_mul_of_nonneg_left (show s ≤ 2*m-t by omega) (by omega)
  have eY := mul_le_mul_of_nonneg_left (show -2*m ≤ y-x by omega) (show 0 ≤ m by omega)
  have base : m*s+m*(-2*m)= -D := by dsimp [D];ring
  have eqS : S=m*s := by linarith only [hf,vv,wS,sS,eY,base]
  have eqW : w*S=1*S := by linarith only [hf,vv,wS,sS,eY,base]
  have eqY : m*(y-x)=m*(-2*m) := by linarith only [hf,vv,wS,sS,eY,base]
  have eqw : w=1 := mul_right_cancel₀ sp.ne' eqW
  have ey := mul_left_cancel₀ (show m ≠ 0 by omega) eqY
  have ex : x=m := by omega
  have ye : y= -m := by omega
  have st : 2*m-t=s := mul_left_cancel₀ (show m ≠ 0 by omega) eqS
  have e : D*u=D-s*t := by
    rw [eqw,one_mul,ex,ye] at he
    dsimp [D,R] at he ⊢
    linear_combination he-m*st
  have gt : s*t < D := by
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ 2*m-s by omega) (show 0 ≤ m by omega)
    dsimp [D]; nlinarith only [hcost,hh]
  have positive : 0 < s*t := mul_pos (by omega) (by omega)
  by_cases z : u=0
  · rw [z,mul_zero] at e;omega
  · have a := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) dp.le
    linarith only [e,a,positive]

private theorem near_corner_triangle_lift_within_counts
    (m s t x y u v w : ℤ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hsm : s < m) (ht : 1 ≤ t)
    (hst : s+t ≤ 2*m) (hcost : s*t < 2*m) (hw : 0 < w) (hwD : w < m*(2*m-s))
    (hx : -m ≤ x ∧ x ≤ m) (hy : -m ≤ y ∧ y ≤ m)
    (ex : x=u*m-v*m+w*(m-t)) (ey : y=u*m+v*(m-s)-w*m) :
    (0 ≤ u ∧ u ≤ m*(s+t)-s*t) ∧ (0 ≤ v ∧ v ≤ m*(2*m-t)) := by
  let D := m*(2*m-s)
  let R := m*(s+t)-s*t
  let S := m*(2*m-t)
  have A : D*u=w*R+x*(m-s)+m*y := by dsimp [D,R];rw [ex,ey];ring
  have B : D*v=w*S+m*(y-x) := by dsimp [D,S];rw [ex,ey];ring
  have p := near_corner_triangle_lift_nonnegative m s t x y u v w hm hs hsm ht hst hcost hw hx hy A B
  have e1 : D*(R-u)=(D-w)*R+(-x)*(m-s)+m*(-y) := by linear_combination -A
  have e2 : D*(S-v)=(D-w)*S+m*((-y)-(-x)) := by linear_combination -B
  have z := near_corner_triangle_lift_nonnegative m s t (-x) (-y) (R-u) (S-v) (D-w) hm hs hsm ht hst hcost
    (by change w < D at hwD; omega) (by omega) (by omega) e1 e2
  change (0 ≤ u ∧ u ≤ R) ∧ (0 ≤ v ∧ v ≤ S)
  omega

theorem near_corner_triangle_square_subsum
    (m s t : ℤ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hsm : s < m) (ht : 1 ≤ t) (hst : s+t ≤ 2*m)
    (hcost : s*t < 2*m) (z : ℤ×ℤ) (hbox : -m ≤ z.1 ∧ z.1 ≤ m ∧ -m ≤ z.2 ∧ z.2 ≤ m)
    (a b c : ℤ×ℤ) (ha : a=(m,m)) (hb : b=(-m,m-s)) (hc : c=(m-t,-m))
    (hw : davenport_triangle_weight a b c=1)
    (hout : ¬∃ p q : ℤ,z.1=p*a.1+q*b.1 ∧ z.2=p*a.2+q*b.2) :
    ∃ u v w : ℤ, (0 ≤ u ∧ u ≤ davenport_det b c) ∧ (0 ≤ v ∧ v ≤ davenport_det c a) ∧
      (0 < w ∧ w < davenport_det a b) ∧ z.1=u*a.1+v*b.1+w*c.1 ∧ z.2=u*a.2+v*b.2+w*c.2 := by
  have d : davenport_det a b=m*(2*m-s) := by rw [ha,hb];dsimp [davenport_det];ring
  have r : davenport_det b c=m*(s+t)-s*t := by rw [hb,hc];dsimp [davenport_det];ring
  have zS : davenport_det c a=m*(2*m-t) := by rw [hc,ha];dsimp [davenport_det];ring
  have hd : 0 < davenport_det a b := d ▸ mul_pos (by omega) (by omega)
  obtain ⟨u,v,w,pw,wd,e1,e2⟩ := primitive_triangle_positive_lattice_representatives a b c z hd hw
  have strict : w < davenport_det a b := by
    by_contra! bad
    have eq := le_antisymm wd bad
    apply hout; refine ⟨u-davenport_det b c,v-davenport_det c a,?_,?_⟩
    · rw [e1,eq];dsimp [davenport_det];ring
    · rw [e2,eq];dsimp [davenport_det];ring
  refine ⟨u,v,w,?_,?_,⟨pw,strict⟩,e1,e2⟩
  all_goals
    have f1 : z.1=u*m-v*m+w*(m-t) := by rw [e1,ha,hb,hc];dsimp;ring
    have f2 : z.2=u*m+v*(m-s)-w*m := by rw [e2,ha,hb,hc];dsimp;ring
    have bounds := near_corner_triangle_lift_within_counts m s t z.1 z.2 u v w hm hs hsm ht hst hcost pw
      (d ▸ strict) ⟨hbox.1,hbox.2.1⟩ hbox.2.2 f1 f2
    first | exact r.symm ▸ bounds.1 | exact zS.symm ▸ bounds.2
