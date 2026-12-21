import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionSameZerosAgree

/-!
# marked_subdivision_diagonal_difference_sum

Topic: graphs   Node: fbed6560c5eb

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Let C be another such solution with the same off-diagonal entries and subdivision diagonal zero set, and write D=C⁻¹. For every t the sum over old i of (A[i,i]−C[i,i]) B[i,t] D[i,t] vanishes.
-/

theorem marked_subdivision_diagonal_difference_sum
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (C : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (cs : C.transpose = C)
    (cp : ∀ i j, i ≠ j → (C i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ca : IsUnit C) (cz : ∀ i, C⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i)
    (hag : ∀ i j, i ≠ j → A i j = C i j)
    (hzero : ∀ e : H.edgeSet, A (.inr e) (.inr e) = 0 ↔ C (.inr e) (.inr e) = 0)
    (t : V ⊕ H.edgeSet) :
    ∑ i : V, (A (.inl i) (.inl i) - C (.inl i) (.inl i)) *
      (A⁻¹ (.inl i) t * C⁻¹ (.inl i) t) = 0 := by
  have he := (marked_subdivision_same_zeros_agree H u v huv A hs hp ha hz
    C cs cp ca cz hd hag hzero).2
  have ab : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have sym (p q) : A⁻¹ p q = A⁻¹ q p := congrFun (congrFun ab q) p
  have mat : A⁻¹ * ((A-C) * C⁻¹) = C⁻¹ - A⁻¹ := by
    rw [Matrix.sub_mul,C.mul_nonsing_inv (C.isUnit_iff_isUnit_det.mp ca),Matrix.mul_sub,
      Matrix.mul_one,← Matrix.mul_assoc,A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp ha),
      Matrix.one_mul]
  have row (i) : ((A-C) * C⁻¹) i t = (A i i - C i i) * C⁻¹ i t := by
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · rfl
    · intro j _ h
      rw [Matrix.sub_apply,hag _ _ h.symm,sub_self,zero_mul]
    · simp
  have r := congrFun (congrFun mat t) t
  rw [Matrix.sub_apply,hz,cz,sub_self,Matrix.mul_apply,Fintype.sum_sum_type] at r
  simp only [row,he,sub_self,zero_mul,mul_zero,Finset.sum_const_zero,add_zero] at r
  rw [← r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sym t]
  ring
