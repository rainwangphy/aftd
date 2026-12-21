import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionIncidentInverseRow

/-!
# marked_subdivision_hollow_response_edge

Topic: graphs   Node: 5844bb1e6833

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Suppose R is symmetric with zero diagonal and AR=diag(d) B. For e subdividing ij, d[e]=2A[e,i]A[e,j]R[i,j]. If A[e,e]=0 and 2A[e,i]B[i,e] differs from one, each zero at an old column of row i of R propagates to row j.
-/

theorem marked_subdivision_hollow_response_edge
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (R : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ) (rsym : R.transpose = R)
    (rz : ∀ i, R i i = 0) (d : V ⊕ H.edgeSet → ℝ) (resp : A * R = Matrix.diagonal d * A⁻¹)
    (i j : V) (hij : H.Adj i j) :
    let s : V ⊕ H.edgeSet := .inr ⟨s(i,j), H.mem_edgeSet.mpr hij⟩
    d s = 2 * A s (.inl i) * A s (.inl j) * R (.inl i) (.inl j) ∧
    (A s s = 0 → A s (.inl i) * (A⁻¹ (.inl i) s + A⁻¹ (.inl i) s) ≠ 1 →
      ∀ k : V, R (.inl i) (.inl k) = 0 → R (.inl j) (.inl k) = 0) := by
  intro s
  have hb : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have sym (p q) : A⁻¹ p q = A⁻¹ q p := congrFun (congrFun hb q) p
  have flip (p q) : R p q = R q p := congrFun (congrFun rsym q) p
  have hsi : s ≠ Sum.inl i := by simp [s]
  have hsj : s ≠ Sum.inl j := by simp [s]
  have hi : (Sum.inl i : V ⊕ H.edgeSet) ≠ Sum.inl j := by simpa using hij.ne
  have row (p : V ⊕ H.edgeSet) : A s s * R s p + A s (.inl i) * R (.inl i) p +
      A s (.inl j) * R (.inl j) p = d s * A⁻¹ s p := by
    have h := congrFun (congrFun resp s) p
    rw [Matrix.mul_apply,Matrix.diagonal_mul] at h
    rw [← h]
    let T : Finset (V ⊕ H.edgeSet) := {s,.inl i,.inl j}
    have eq : ∑ q ∈ T, A s q * R q p = ∑ q, A s q * R q p := by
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
  rw [hz,rz,mul_zero,zero_add,mul_zero] at e
  rw [rz,mul_zero,add_zero,flip (.inl j) (.inl i),flip s,sym s] at f
  rw [rz,mul_zero,add_zero,flip s,sym s] at g
  have r := (marked_subdivision_incident_inverse_row H u v huv A hs hp ha hz i j hij).1 s
  change A s s * A⁻¹ s s + A s (.inl i) * A⁻¹ (.inl i) s +
    A s (.inl j) * A⁻¹ (.inl j) s = if s=s then 1 else 0 at r
  rw [hz,mul_zero,zero_add,if_pos rfl] at r
  have eq : d s = 2 * A s (.inl i) * A s (.inl j) * R (.inl i) (.inl j) := by
    linear_combination A s s * e - A s (.inl i) * f - A s (.inl j) * g - d s * r
  refine ⟨eq,?_⟩
  intro hzero hn k h
  have ds : d s = 0 := by
    apply (mul_eq_zero.mp (show d s *
      (A s (.inl i) * (A⁻¹ (.inl i) s + A⁻¹ (.inl i) s) - 1) = 0 by
        rw [hzero,zero_mul,zero_add] at f
        linear_combination -eq - 2 * A s (.inl i) * f)).resolve_right (sub_ne_zero.mpr hn)
  have y : A s (.inl j) ≠ 0 := (hp s _ hsj).mpr (by
    change j ∈ s(i,j)
    simp)
  have q := row (.inl k)
  rw [hzero,h,ds,zero_mul,mul_zero,zero_mul,zero_add,zero_add] at q
  exact (mul_eq_zero.mp q).resolve_left y
