import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision

/-!
# marked_subdivision_diagonal_from_inverse

Topic: graphs   Node: 55242186bd03

Provenance: original. Related work: OP-4068, proposed in AFTD following OP-3804 and the zero inverse diagonal formulation of property (P) in arXiv:2612.24884, Section 1.

Let V be a finite type with decidable equality and H a simple graph on V with decidable adjacency. Let u and v be distinct vertices. On the index type V ⊕ H.edgeSet for the marked subdivision (subdivide every edge once and add uv), let A be a real square matrix with A.transpose = A, with A[p,q] nonzero exactly on adjacent pairs for p ≠ q, with IsUnit A and with all entries of the diagonal of A⁻¹ zero. Write B=A⁻¹ and regard original vertices as left summands. For any i,j in V with H.Adj i j, let s be the right summand corresponding to the edge {i,j}. Then A[s,s] = −2 A[s,i] A[s,j] B[i,j].
-/

theorem marked_subdivision_diagonal_from_inverse
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (i j : V) (hij : H.Adj i j) :
    let s : V ⊕ H.edgeSet := Sum.inr ⟨s(i,j), H.mem_edgeSet.mpr hij⟩
    A s s = -2 * A s (.inl i) * A s (.inl j) * A⁻¹ (.inl i) (.inl j) := by
  intro s
  have hb : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have sym (p q) : A⁻¹ p q = A⁻¹ q p := congrFun (congrFun hb q) p
  have hsi : s ≠ Sum.inl i := by simp [s]
  have hsj : s ≠ Sum.inl j := by simp [s]
  have hi : (Sum.inl i : V ⊕ H.edgeSet) ≠ Sum.inl j := by simpa using hij.ne
  have row (p : V ⊕ H.edgeSet) : A s s * A⁻¹ s p + A s (.inl i) * A⁻¹ (.inl i) p +
      A s (.inl j) * A⁻¹ (.inl j) p = if s=p then 1 else 0 := by
    have h := congrFun (congrFun (A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha)) s) p
    rw [Matrix.mul_apply,Matrix.one_apply] at h
    rw [← h]
    let T : Finset (V ⊕ H.edgeSet) := {s,.inl i,.inl j}
    have eq : ∑ q ∈ T, A s q * A⁻¹ q p = ∑ q, A s q * A⁻¹ q p := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      have hq' : s ≠ q := by intro he; exact hq (by rw [← he]; simp [T])
      have no : ¬ (marked_subdivision H u v huv).Adj s q := by
        cases q with
        | inr e => exact id
        | inl k =>
          change ¬ k ∈ s(i,j)
          rw [Sym2.mem_iff]
          rintro (rfl | rfl) <;> exact hq (by simp [T])
      rw [not_ne_iff.mp (mt (hp _ _ hq').mp no),zero_mul]
    rw [← eq]
    simp [T,hsi,hsj,hi,add_assoc]
  have e := row s
  have f := row (.inl i)
  have g := row (.inl j)
  rw [hz, mul_zero, zero_add, if_pos rfl, sym _ s, sym (.inl j) s] at e
  rw [hz, mul_zero, add_zero, sym (.inl j) (.inl i), if_neg hsi] at f
  rw [hz, mul_zero, add_zero, if_neg hsj] at g
  linear_combination A s (.inl i) * f + A s (.inl j) * g - A s s * e
