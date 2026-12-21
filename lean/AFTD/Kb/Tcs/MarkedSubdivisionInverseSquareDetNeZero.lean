import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionMixedOriginalKernel
import AFTD.Kb.Tcs.MarkedSubdivisionHollowResponseZeroEdges

/-!
# marked_subdivision_inverse_square_det_ne_zero

Topic: graphs   Node: e55091b334e4

Provenance: original. Related work: OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Then the determinant of the entrywise square of B is nonzero for every such solution.
-/

theorem marked_subdivision_inverse_square_det_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i) :
    (Matrix.of fun i j => (A⁻¹ i j) ^ 2).det ≠ 0 := by
  let J := Matrix.of fun i j => (A⁻¹ i j) ^ 2
  have hb : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have sym (p q) : A⁻¹ p q = A⁻¹ q p := congrFun (congrFun hb q) p
  have ker (d : V ⊕ H.edgeSet → ℝ) (h : J.mulVec d = 0) : d = 0 := by
    let R := A⁻¹ * Matrix.diagonal d * A⁻¹
    have rsym : R.transpose = R := by
      unfold R
      rw [Matrix.transpose_mul,Matrix.transpose_mul,hb,Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    have resp : A * R = Matrix.diagonal d * A⁻¹ := by
      unfold R
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha),
        Matrix.one_mul]
    have dot (i) : ∑ j, d j * (A⁻¹ j i * A⁻¹ j i) = 0 := by
      have eq := congrFun h i
      change ∑ j, (A⁻¹ i j)^2 * d j = 0 at eq
      rw [← eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sym i,pow_two,mul_comm]
    have rz (i) : R i i = 0 := by
      unfold R
      rw [Matrix.mul_apply,← dot i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal,sym i]
      ring
    have right := marked_subdivision_hollow_response_zero_edges H u v huv A hs hp ha hz
      R rsym rz d resp hd
    have left := marked_subdivision_mixed_original_kernel H u v huv A hs hp ha hz
      A hs hp ha hz hd (fun _ _ _ => rfl) (fun _ => Iff.rfl) (fun i => d (.inl i)) (by
        intro t
        simpa only [Fintype.sum_sum_type,right,zero_mul,Finset.sum_const_zero,add_zero] using dot t)
    funext i
    cases i with
    | inl i => exact left i
    | inr e => exact right e
  apply IsUnit.ne_zero
  apply J.isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro d e eq
  apply sub_eq_zero.mp
  apply ker
  rw [Matrix.mulVec_sub,eq,sub_self]
