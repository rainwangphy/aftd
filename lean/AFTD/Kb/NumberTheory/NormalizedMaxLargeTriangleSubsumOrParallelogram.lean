import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.DavenportTriangleWeight
import AFTD.Kb.NumberTheory.DavenportTriangleWeightDvdThirdCoefficient
import AFTD.Kb.NumberTheory.PrimitiveTrianglePositiveLatticeRepresentatives
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.Tcs.V

/-!
# normalized_max_large_triangle_subsum_or_parallelogram

Topic: elementary_number_theory   Node: a79bc123619f

Provenance: helper lemma. AFTD, OP-197 campaign, supporting arXiv:2610.16562, Conjecture 1

For a positively oriented integer triangle with positive cofactors of gcd one and doubled area A, let p be an integer point. Suppose each replacement triangle has absolute doubled area at most A times its cofactor gcd and strictly less than 2A. Then p is a subsum of the primitive triangle relation or it completes a parallelogram on its three vertices.
-/

private theorem integer_box_along_positive_relation_or_mixed_coordinates
    {ι : Type*} [Fintype ι] [Nonempty ι] (z c : ι → ℤ) (hc : ∀ i,0 < c i) :
    (∃ k : ℤ,∀ i,0  ≤  z i-k*c i ∧ z i-k*c i  ≤  c i) ∨
    (∃ (k : ℤ) (i j : ι),0  <  z i-k*c i ∧ z j-k*c j  <  0) := by
  classical
  obtain ⟨j,_,lo⟩ := Finset.exists_min_image Finset.univ (fun i => z i/c i) Finset.univ_nonempty
  let h := z j/c j
  have low (i) : 0  ≤  z i-h*c i := by
    have hq : h  ≤  z i/c i := lo i (Finset.mem_univ i)
    have hi := mul_le_mul_of_nonneg_right hq (hc i).le
    have div := Int.ediv_mul_le (z i) (hc i).ne'
    linarith only [hi,div]
  have strict : z j-h*c j  <  c j := by
    have eq := Int.emod_add_mul_ediv (z j) (c j)
    change z j%c j+c j*h=z j at eq
    have lt := Int.emod_lt_of_pos (z j) (hc j)
    nlinarith only [eq,lt]
  by_cases upper : ∀ i,z i-h*c i ≤ c i
  · exact Or.inl ⟨h,fun i => ⟨low i,upper i⟩⟩
  push_neg at upper
  obtain ⟨i,hi⟩ := upper
  exact Or.inr ⟨h+1,i,j,by nlinarith only [hi],by nlinarith only [strict]⟩

private theorem triangle_subsum_or_mixed_integral_representation
    (a b c p : ℤ×ℤ) (hR : 0  <  davenport_det b c) (hS : 0  <  davenport_det c a)
    (hD : 0  <  davenport_det a b) (hw : davenport_triangle_weight a b c=1) :
    ∃ (u v w : ℤ),p.1=u*a.1+v*b.1+w*c.1 ∧ p.2=u*a.2+v*b.2+w*c.2 ∧
    ((0 ≤ u ∧ u ≤ davenport_det b c) ∧ (0 ≤ v ∧ v ≤ davenport_det c a) ∧ (0 ≤ w ∧ w ≤ davenport_det a b) ∨
     ((0 < u ∨ 0 < v ∨ 0 < w) ∧ (u < 0 ∨ v < 0 ∨ w < 0))) := by
  obtain ⟨U,V,W,_,_,ex,ey⟩ := primitive_triangle_positive_lattice_representatives a b c p hD hw
  let Z : Fin 3 → ℤ := ![U,V,W]
  let H : Fin 3 → ℤ := ![davenport_det b c,davenport_det c a,davenport_det a b]
  have pos : ∀ i,0 < H i := by intro i;fin_cases i <;> first | exact hR | exact hS | exact hD
  have rep (k : ℤ) :
      p.1=(U-k*H 0)*a.1+(V-k*H 1)*b.1+(W-k*H 2)*c.1 ∧
      p.2=(U-k*H 0)*a.2+(V-k*H 1)*b.2+(W-k*H 2)*c.2 := by
    constructor
    · rw [ex]; dsimp [H,davenport_det];ring
    · rw [ey]; dsimp [H,davenport_det];ring
  rcases integer_box_along_positive_relation_or_mixed_coordinates Z H pos with ⟨k,h⟩|⟨k,i,j,hi,hj⟩
  · exact ⟨_,_,_,(rep k).1,(rep k).2,Or.inl ⟨h 0,h 1,h 2⟩⟩
  · refine ⟨_,_,_,(rep k).1,(rep k).2,Or.inr ⟨?_,?_⟩⟩
    · fin_cases i <;> first | exact Or.inl hi | exact Or.inr (Or.inl hi) | exact Or.inr (Or.inr hi)
    · fin_cases j <;> first | exact Or.inl hj | exact Or.inr (Or.inl hj) | exact Or.inr (Or.inr hj)

private def mtArea (a b c : ℤ×ℤ) : ℤ :=
  davenport_det b c+davenport_det c a+davenport_det a b

private theorem mtArea_replace_one (a b c p : ℤ×ℤ) (u v w : ℤ)
    (ex : p.1=u*a.1+v*b.1+w*c.1) (ey : p.2=u*a.2+v*b.2+w*c.2) :
    mtArea p b c=mtArea a b c*u+(1-u-v-w)*davenport_det b c ∧
    mtArea a p c=mtArea a b c*v+(1-u-v-w)*davenport_det c a ∧
    mtArea a b p=mtArea a b c*w+(1-u-v-w)*davenport_det a b := by
  simp only [mtArea,davenport_det,ex,ey]
  constructor
  · ring
  · constructor <;> ring

private theorem normalized_max_triangle_mixed_coefficients_are_affine
    {ι : Type*} (A t : ℤ) (B z weight : ι → ℤ) (hA : 0 < A) (pos : ∀ i,0 < B i)
    (normalized : ∀ i,|A*z i+t*B i| ≤ A*weight i)
    (dvd : ∀ i,z i ≠ 0 → weight i ≤ |z i|)
    (mixed : (∃ i,0 < z i) ∧ (∃ i,z i < 0)) : t=0 := by
  obtain ⟨⟨i,ip⟩,⟨j,jn⟩⟩ := mixed
  apply le_antisymm
  · by_contra! bad
    have h := mul_le_mul_of_nonneg_left (dvd i ip.ne') hA.le
    rw [abs_of_pos ip] at h
    have n := (abs_le.mp (normalized i)).2
    nlinarith only [h,n,mul_pos bad (pos i)]
  · by_contra! bad
    have h := mul_le_mul_of_nonneg_left (dvd j jn.ne) hA.le
    rw [abs_of_neg jn] at h
    have n := (abs_le.mp (normalized j)).1
    nlinarith only [h,n,mul_neg_of_neg_of_pos bad (pos j)]

theorem normalized_max_large_triangle_subsum_or_parallelogram
    (a b c p : ℤ×ℤ) (hR : 0 < davenport_det b c) (hS : 0 < davenport_det c a)
    (hD : 0 < davenport_det a b) (hw : davenport_triangle_weight a b c=1)
    (A : ℤ) (area : A=davenport_det b c+davenport_det c a+davenport_det a b)
    (normalized :
      |davenport_det b c+davenport_det c p+davenport_det p b|  ≤  A*davenport_triangle_weight b c p ∧
      |davenport_det p c+davenport_det c a+davenport_det a p|  ≤  A*davenport_triangle_weight c a p ∧
      |davenport_det b p+davenport_det p a+davenport_det a b|  ≤  A*davenport_triangle_weight a b p)
    (diameter :
      |davenport_det b c+davenport_det c p+davenport_det p b|  <  2*A ∧
      |davenport_det p c+davenport_det c a+davenport_det a p|  <  2*A ∧
      |davenport_det b p+davenport_det p a+davenport_det a b|  <  2*A) :
    (∃ u v w : ℤ,(0 ≤ u ∧ u ≤ davenport_det b c) ∧ (0 ≤ v ∧ v ≤ davenport_det c a) ∧ (0 ≤ w ∧ w ≤ davenport_det a b) ∧
      p.1=u*a.1+v*b.1+w*c.1 ∧ p.2=u*a.2+v*b.2+w*c.2) ∨
      (p=a+b-c ∨ p=b+c-a ∨ p=c+a-b) := by
  obtain ⟨u,v,w,ex,ey,bounds|mix⟩ := triangle_subsum_or_mixed_integral_representation a b c p hR hS hD hw
  · exact Or.inl ⟨u,v,w,bounds.1,bounds.2.1,bounds.2.2,ex,ey⟩
  right
  have pos : 0 < A := by omega
  let t := 1-u-v-w
  let H : Fin 3 → ℤ := ![davenport_det b c,davenport_det c a,davenport_det a b]
  let z : Fin 3 → ℤ := ![u,v,w]
  let wt : Fin 3 → ℤ := ![(davenport_triangle_weight b c p:ℤ),(davenport_triangle_weight c a p:ℤ),(davenport_triangle_weight a b p:ℤ)]
  obtain ⟨e1,e2,e3⟩ := mtArea_replace_one a b c p u v w ex ey
  change A=mtArea a b c at area
  rw [←area] at e1 e2 e3
  change |mtArea p b c|  ≤  _ ∧ |mtArea a p c|  ≤  _ ∧ |mtArea a b p|  ≤  _ at normalized
  change |mtArea p b c|  <  _ ∧ |mtArea a p c|  <  _ ∧ |mtArea a b p|  <  _ at diameter
  rw [e1,e2,e3] at normalized diameter
  have cy (i j k : ℤ×ℤ) : davenport_triangle_weight i j k=davenport_triangle_weight j k i := by
    unfold davenport_triangle_weight
    ac_rfl
  have factor (i j k : ℤ×ℤ) (uu vv tt : ℤ) (h : davenport_triangle_weight i j k=1)
      (x : p.1=uu*i.1+vv*j.1+tt*k.1) (y : p.2=uu*i.2+vv*j.2+tt*k.2) (nonzero : tt ≠ 0) :
      (davenport_triangle_weight i j p:ℤ)  ≤  |tt| := by
    have d := davenport_triangle_weight_dvd_third_coefficient i j k p uu vv tt x y
    rw [h,mul_one] at d
    have le := (Nat.cast_le (α:=ℤ)).mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) d)
    rwa [Int.natCast_natAbs] at le
  have dv (i : Fin 3) (ne : z i ≠ 0) : wt i ≤ |z i| := by
    fin_cases i
    · exact factor b c a v w u ((cy a b c).symm.trans hw)
        (by linear_combination ex) (by linear_combination ey) ne
    · exact factor c a b w u v ((cy c a b).trans hw)
        (by linear_combination ex) (by linear_combination ey) ne
    · exact factor a b c u v w hw ex ey ne
  have zero : t=0 := by
    apply normalized_max_triangle_mixed_coefficients_are_affine A t H z wt pos
      (fun i => by fin_cases i <;> first | exact hR | exact hS | exact hD)
      (fun i => by fin_cases i <;> first | exact normalized.1 | exact normalized.2.1 | exact normalized.2.2) dv
    constructor
    · rcases mix.1 with h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rcases mix.2 with h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  have range (j B : ℤ) (h : |A*j+t*B| < 2*A) : -1 ≤ j ∧ j ≤ 1 := by
    rw [zero,zero_mul,add_zero,abs_mul,abs_of_pos pos,mul_comm 2 A] at h
    have small := (mul_lt_mul_iff_right₀ pos).mp h
    have hl := abs_lt.mp small
    omega
  have cu := range u _ diameter.1
  have cv := range v _ diameter.2.1
  have cw := range w _ diameter.2.2
  dsimp [t] at zero
  have three : (u=1 ∧ v=1 ∧ w= -1) ∨ (u= -1 ∧ v=1 ∧ w=1) ∨ (u=1 ∧ v= -1 ∧ w=1) := by omega
  rcases three with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · left;apply Prod.ext <;> dsimp <;> first | linarith only [ex] | linarith only [ey]
  · right;left;apply Prod.ext <;> dsimp <;> first | linarith only [ex] | linarith only [ey]
  · right;right;apply Prod.ext <;> dsimp <;> first | linarith only [ex] | linarith only [ey]
