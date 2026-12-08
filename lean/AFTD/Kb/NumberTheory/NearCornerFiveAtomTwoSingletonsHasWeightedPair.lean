import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.NearCornerTriangleSquareSubsum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# near_corner_five_atom_two_singletons_has_weighted_pair

Topic: elementary_number_theory   Node: 8fa3086a49e2

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

A five-point atom extending the specified primitive near-extremal corner triangle with one occurrence each of two outside-lattice points satisfies the cofactor-gcd weighted-pair inequality on its two upper anchors, under the displayed square and minimality hypotheses.
-/

private theorem primitive_triangle_kernel_integer_multiple
    (a b c : ℤ×ℤ) (hd : 0 < davenport_det a b) (hw : davenport_triangle_weight a b c=1)
    (u v t : ℤ) (e1 : u*a.1+v*b.1+t*c.1=0) (e2 : u*a.2+v*b.2+t*c.2=0) :
    ∃ n : ℤ, u=n*davenport_det b c ∧ v=n*davenport_det c a ∧ t=n*davenport_det a b := by
  let D := davenport_det a b
  have hh := davenport_triangle_weight_dvd_third_coefficient a b c (0,0) u v t e1.symm e2.symm
  have w0 : davenport_triangle_weight a b (0,0)=D.natAbs := by simp [davenport_triangle_weight,davenport_det,D]
  rw [w0,hw,mul_one] at hh
  have cast : (D.natAbs:ℤ) ∣ (t.natAbs:ℤ) := by exact_mod_cast hh
  rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos hd] at cast
  obtain ⟨n,te⟩ := (dvd_abs D t).mp cast
  change t=D*n at te
  rw [te] at e1 e2
  have ea : D*u=D*(n*davenport_det b c) := by
    dsimp only [D,davenport_det] at *
    linear_combination b.2*e1-b.1*e2
  have eb : D*v=D*(n*davenport_det c a) := by
    dsimp only [D,davenport_det] at *
    linear_combination a.1*e2-a.2*e1
  exact ⟨n,mul_left_cancel₀ hd.ne' ea,mul_left_cancel₀ hd.ne' eb,te.trans (mul_comm ..)⟩

private theorem primitive_triangle_two_singleton_lifts_fill_once
    (a b c p z : ℤ×ℤ) (hd : 0 < davenport_det a b) (hw : davenport_triangle_weight a b c=1)
    (x y f u v t h j k : ℤ) (hf : 0 < f)
    (pu : 0 ≤ u ∧ u ≤ davenport_det b c) (pv : 0 ≤ v ∧ v ≤ davenport_det c a) (pt : 0 < t ∧ t ≤ davenport_det a b)
    (zu : 0 ≤ h ∧ h ≤ davenport_det b c) (zv : 0 ≤ j ∧ j ≤ davenport_det c a) (zt : 0 < k ∧ k ≤ davenport_det a b)
    (p1 : p.1=u*a.1+v*b.1+t*c.1) (p2 : p.2=u*a.2+v*b.2+t*c.2)
    (z1 : z.1=h*a.1+j*b.1+k*c.1) (z2 : z.2=h*a.2+j*b.2+k*c.2)
    (xa : x*a.1+y*b.1+f*c.1+p.1+z.1=0) (xb : x*a.2+y*b.2+f*c.2+p.2+z.2=0)
    (hmin : ∀ i j k : ℤ, 0 ≤ i → i ≤ x → 0 ≤ j → j ≤ y → 0 ≤ k → k ≤ f →
      i*a.1+j*b.1+k*c.1+p.1=0 → i*a.2+j*b.2+k*c.2+p.2=0 → False) :
    x+u+h=davenport_det b c ∧ y+v+j=davenport_det c a ∧ f+t+k=davenport_det a b := by
  let R := davenport_det b c
  let S := davenport_det c a
  let D := davenport_det a b
  have eq1 : (x+u+h)*a.1+(y+v+j)*b.1+(f+t+k)*c.1=0 := by linear_combination xa-p1-z1
  have eq2 : (x+u+h)*a.2+(y+v+j)*b.2+(f+t+k)*c.2=0 := by linear_combination xb-p2-z2
  obtain ⟨n,er,es,ed⟩ := primitive_triangle_kernel_integer_multiple a b c hd hw (x+u+h) (y+v+j) (f+t+k) eq1 eq2
  change x+u+h=n*R at er
  change y+v+j=n*S at es
  change f+t+k=n*D at ed
  have rp : 0 ≤ R := pu.1.trans pu.2
  have sp : 0 ≤ S := pv.1.trans pv.2
  have dp : 0 < D := hd
  have np : 0 < n := by
    by_contra! bad
    have h := mul_nonpos_of_nonpos_of_nonneg bad dp.le
    linarith only [h,ed,hf,pt.1,zt.1]
  have ne : n=1 := by
    by_contra no
    have large : 2 ≤ n := by omega
    have aR := mul_le_mul_of_nonneg_right large rp
    have aS := mul_le_mul_of_nonneg_right large sp
    have aD := mul_le_mul_of_nonneg_right large dp.le
    apply hmin (R-u) (S-v) (D-t) (sub_nonneg.mpr pu.2) (by have leq : h ≤ R := zu.2; linarith only [er,leq,aR])
      (sub_nonneg.mpr pv.2) (by have leq : j ≤ S := zv.2; linarith only [es,leq,aS])
      (sub_nonneg.mpr pt.2) (by have leq : k ≤ D := zt.2; linarith only [ed,leq,aD])
    · rw [p1];dsimp [R,S,D,davenport_det];ring
    · rw [p2];dsimp [R,S,D,davenport_det];ring
  simpa only [ne,one_mul] using (And.intro er (And.intro es ed))

theorem near_corner_five_atom_two_singletons_has_weighted_pair
    (m s t : ℤ) (hm : 2 ≤ m) (hs : 1 ≤ s) (hsm : s < m) (ht : 1 ≤ t) (hst : s+t ≤ 2*m)
    (hcost : s*t < 2*m) (a b c p z : ℤ×ℤ) (ha : a=(m,m)) (hb : b=(-m,m-s)) (hc : c=(m-t,-m))
    (hw : davenport_triangle_weight a b c=1)
    (hp : -m ≤ p.1 ∧ p.1 ≤ m ∧ -m ≤ p.2 ∧ p.2 ≤ m)
    (hz : -m ≤ z.1 ∧ z.1 ≤ m ∧ -m ≤ z.2 ∧ z.2 ≤ m)
    (po : ¬∃ u v : ℤ,p.1=u*a.1+v*b.1 ∧ p.2=u*a.2+v*b.2)
    (zo : ¬∃ u v : ℤ,z.1=u*a.1+v*b.1 ∧ z.2=u*a.2+v*b.2)
    (x y f : ℤ) (hf : 0 < f)
    (xa : x*a.1+y*b.1+f*c.1+p.1+z.1=0) (xb : x*a.2+y*b.2+f*c.2+p.2+z.2=0)
    (hmin : ∀ i j k : ℤ, 0 ≤ i → i ≤ x → 0 ≤ j → j ≤ y → 0 ≤ k → k ≤ f →
      i*a.1+j*b.1+k*c.1+p.1=0 → i*a.2+j*b.2+k*c.2+p.2=0 → False) :
    f*(davenport_triangle_weight a b c:ℤ)+(davenport_triangle_weight a b p:ℤ)+
      (davenport_triangle_weight a b z:ℤ) ≤ davenport_det a b := by
  obtain ⟨u,v,w,pu,pv,pw,p1,p2⟩ := near_corner_triangle_square_subsum m s t hm hs hsm ht hst hcost p hp a b c ha hb hc hw po
  obtain ⟨i,j,k,zu,zv,zk,z1,z2⟩ := near_corner_triangle_square_subsum m s t hm hs hsm ht hst hcost z hz a b c ha hb hc hw zo
  have hd : 0 < davenport_det a b := pw.1.trans pw.2
  obtain ⟨_,_,sum⟩ := primitive_triangle_two_singleton_lifts_fill_once a b c p z hd hw x y f u v w i j k hf
    pu pv ⟨pw.1,pw.2.le⟩ zu zv ⟨zk.1,zk.2.le⟩ p1 p2 z1 z2 xa xb hmin
  have term (q : ℤ×ℤ) (i j k : ℤ) (hk : 0 < k) (e1 : q.1=i*a.1+j*b.1+k*c.1)
      (e2 : q.2=i*a.2+j*b.2+k*c.2) : (davenport_triangle_weight a b q:ℤ) ≤ k := by
    have dv := davenport_triangle_weight_dvd_third_coefficient a b c q i j k e1 e2
    rw [hw,mul_one] at dv
    have leq := (Nat.cast_le (α:=ℤ)).mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hk.ne') dv)
    rwa [Int.natCast_natAbs,abs_of_pos hk] at leq
  have pt := term p u v w pw.1 p1 p2
  have zt := term z i j k zk.1 z1 z2
  rw [hw,Nat.cast_one,mul_one]
  omega
