import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# planar_three_block_signed_area_identity

Topic: elementary_number_theory   Node: 37c292993a09

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

For a planar zero-sum sequence divided into three nonempty blocks, the sum of signed doubled triangle areas over one term from each block equals the total length times the determinant of the first two block sums.
-/

private theorem dbox_sum_det_left {n : ℕ} (P : Fin n → ℤ×ℤ) (v : ℤ×ℤ) :
    (∑ i,davenport_det (P i) v)=davenport_det (∑ i,P i) v := by
  simp [davenport_det,Prod.fst_sum,Prod.snd_sum,Finset.sum_sub_distrib,Finset.sum_mul]

private theorem dbox_sum_det_right {n : ℕ} (u : ℤ×ℤ) (P : Fin n → ℤ×ℤ) :
    (∑ i,davenport_det u (P i))=davenport_det u (∑ i,P i) := by
  simp [davenport_det,Prod.fst_sum,Prod.snd_sum,Finset.sum_sub_distrib,Finset.mul_sum]

theorem planar_three_block_signed_area_identity
    {r s t : ℕ} (P : Fin r → ℤ×ℤ) (Q : Fin s → ℤ×ℤ) (R : Fin t → ℤ×ℤ)
    (hs : (∑ i,P i)+(∑ j,Q j)+(∑ k,R k)=0) :
    (∑ i,∑ j,∑ k, (davenport_det (P i) (Q j)+davenport_det (Q j) (R k)+
      davenport_det (R k) (P i))) =
      ((r:ℤ)+s+t)*davenport_det (∑ i,P i) (∑ j,Q j) := by
  classical
  let U := ∑ i,P i
  let V := ∑ j,Q j
  let W := ∑ k,R k
  have hx := congrArg Prod.fst hs
  have hy := congrArg Prod.snd hs
  change U.1+V.1+W.1=0 at hx
  change U.2+V.2+W.2=0 at hy
  have eq1 : davenport_det V W = davenport_det U V := by
    dsimp only [davenport_det]
    linear_combination V.1*hy - V.2*hx
  have eq2 : davenport_det W U = davenport_det U V := by
    dsimp only [davenport_det]
    linear_combination U.2*hx - U.1*hy
  simp_rw [Finset.sum_add_distrib]
  have A : (∑ i : Fin r,∑ j : Fin s,∑ _k : Fin t, davenport_det (P i) (Q j)) =
      (t:ℤ)*davenport_det U V := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
      dbox_sum_det_right,dbox_sum_det_left,U,V]
  have B : (∑ _i : Fin r,∑ j : Fin s,∑ k : Fin t, davenport_det (Q j) (R k)) =
      (r:ℤ)*davenport_det V W := by
    simp only [dbox_sum_det_right,dbox_sum_det_left,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,V,W]
  have C : (∑ i : Fin r,∑ _j : Fin s,∑ k : Fin t, davenport_det (R k) (P i)) =
      (s:ℤ)*davenport_det W U := by
    simp only [dbox_sum_det_left,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←Finset.mul_sum,dbox_sum_det_right,W,U]
  rw [A,B,C,eq1,eq2]
  change _ = _*davenport_det U V
  ring
