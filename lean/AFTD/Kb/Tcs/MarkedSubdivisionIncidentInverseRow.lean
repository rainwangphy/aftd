import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision

/-!
# marked_subdivision_incident_inverse_row

Topic: graphs   Node: 34c4f5278f7b

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. For e subdividing ij, row e of AB is the sum of rows e,i,j of B weighted by the corresponding entries of A. If A[e,e] is nonzero, both A[e,i]B[i,e] and A[e,j]B[j,e] are 1/2.
-/

theorem marked_subdivision_incident_inverse_row
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (i j : V) (hij : H.Adj i j) :
    let s : V ⊕ H.edgeSet := Sum.inr ⟨s(i,j), H.mem_edgeSet.mpr hij⟩
    (∀ p : V ⊕ H.edgeSet, A s s * A⁻¹ s p + A s (.inl i) * A⁻¹ (.inl i) p +
      A s (.inl j) * A⁻¹ (.inl j) p = if s=p then 1 else 0) ∧
    (A s s ≠ 0 → 2 * A s (.inl i) * A⁻¹ (.inl i) s = 1 ∧
      2 * A s (.inl j) * A⁻¹ (.inl j) s = 1) := by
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
  refine ⟨row, fun h => ?_⟩
  have e := row s
  have f := row (.inl i)
  have g := row (.inl j)
  rw [hz, mul_zero, zero_add, if_pos rfl] at e
  rw [hz, mul_zero, add_zero, sym (.inl j) (.inl i), if_neg hsi, sym s] at f
  rw [hz, mul_zero, add_zero, if_neg hsj, sym s] at g
  have same : A s (.inl i) * A⁻¹ (.inl i) s = A s (.inl j) * A⁻¹ (.inl j) s := by
    apply mul_left_cancel₀ h
    linear_combination A s (.inl i) * f - A s (.inl j) * g
  constructor <;> linarith
