import AFTD.Prelude

/-!
# spherical_squared_distance_potential_dispersion_bound

Topic: graphs   Node: 45763b877c60

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For a finite probability distribution on a real Hilbert sphere with squared radius c, the weighted squared-distance energy S and absolute potential dispersion A satisfy kS+TA≤c(k+T²/(2k)) for k>0 and T≥0.
-/

open Finset
open scoped RealInnerProductSpace

theorem spherical_squared_distance_potential_dispersion_bound
    {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : V → E) (w : V → ℝ) (c k T : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i = 1) (hc : ∀ i, ‖x i‖^2 = c)
    (hk : 0 < k) (hT : 0 ≤ T) :
    let P := fun i => ∑ j, w j * ‖x i - x j‖^2
    let S := (∑ i, w i * P i)/2
    let A := (∑ i, w i * ∑ j, w j * |P i-P j|)/2
    k*S+T*A ≤ (k+T^2/(2*k))*c := by
  classical
  let m := ∑ i, w i • x i
  let P := fun i => ∑ j, w j * ‖x i - x j‖^2
  have dot (i) : ⟪x i,m⟫ = ∑ j, w j * ⟪x i,x j⟫ := by
    simp [m,inner_sum,real_inner_smul_right]
  have potential (i) : P i = 2*c - 2*⟪x i,m⟫ := by
    unfold P
    simp_rw [norm_sub_sq_real,hc]
    rw [dot,Finset.mul_sum]
    calc
      _ = ∑ j, (w j*(2*c)-2*(w j*⟪x i,x j⟫)) := by
        apply sum_congr rfl; intro j _; ring
      _ = _ := by rw [sum_sub_distrib,←sum_mul,hW,one_mul]
  have mdot : ∑ i, w i * ⟪x i,m⟫ = ‖m‖^2 := by
    calc
      _ = ⟪m,m⟫ := by
        conv_rhs => lhs; dsimp only [m]
        rw [sum_inner]; simp only [real_inner_smul_left]
      _ = _ := real_inner_self_eq_norm_sq m
  have mean : ∑ i, w i*P i = 2*(c-‖m‖^2) := by
    simp_rw [potential,mul_sub]
    rw [sum_sub_distrib,←sum_mul,hW,one_mul]
    have e : (∑ i, w i*(2*⟪x i,m⟫)) = 2*(∑ i, w i*⟪x i,m⟫) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [e,mdot] <;> ring
  have point (i j) : (T/2)*|P i-P j| ≤ k*‖m‖^2+T^2/(4*k)*‖x i-x j‖^2 := by
    have hd : P i-P j = -2*⟪x i-x j,m⟫ := by
      rw [potential,potential,inner_sub_left]; ring
    rw [hd,abs_mul]; norm_num
    have hcs := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x i-x j) m) hT
    have hky := sq_nonneg (2*k*‖m‖-T*‖x i-x j‖)
    have hak := mul_le_mul_of_nonneg_left hcs hk.le
    field_simp [ne_of_gt hk]
    nlinarith only [hky,hak]
  have scale (q : ℝ) (f : V → ℝ) : (∑ i, w i*(q*f i))=q*∑ i, w i*f i := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have row (i) : (T/2)*(∑ j, w j*|P i-P j|) ≤ k*‖m‖^2+T^2/(4*k)*P i := by
    have h := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (point i j) (hw j))
    simp only [mul_add,sum_add_distrib,←sum_mul,hW,one_mul] at h
    rw [scale (T/2),scale (T^2/(4*k))] at h
    exact h
  have sums := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (row i) (hw i))
  simp only [mul_add,sum_add_distrib,←sum_mul,hW,one_mul] at sums
  rw [scale,scale,mean] at sums
  change k*((∑ i,w i*P i)/2)+T*((∑ i,w i*∑ j,w j*|P i-P j|)/2) ≤ _
  rw [mean]
  have hn : 0 ≤ T^2/(4*k)*‖m‖^2 := by positivity
  have he : T^2/(2*k) = 2*(T^2/(4*k)) := by field_simp; ring
  rw [he]; linarith only [sums,hn]
