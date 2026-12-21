import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision
import AFTD.Kb.Tcs.MarkedSubdivisionDiagonalFromInverse
import AFTD.Kb.Tcs.MarkedSubdivisionZeroEdgeInduction
import AFTD.Kb.Tcs.MarkedSubdivisionInverseRowScaling

/-!
# marked_subdivision_inverse_two_classes

Topic: graphs   Node: 5e79ba993b1f

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Assume minimum degree of H at least three. Then B[u,v] is nonzero. Each old vertex has exactly one zero among its inverse entries at the two marks. B[i,j]=0 exactly when i and j have the same zero mark, which on an edge is also equivalent to A[e,e]=0.
-/

theorem marked_subdivision_inverse_two_classes
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (hd : ∀ i : V, 3 ≤ H.degree i) :
    let B := fun i j : V => A⁻¹ (.inl i) (.inl j)
    B u v ≠ 0 ∧ (∀ i, B i u = 0 ↔ B i v ≠ 0) ∧
    (∀ i j, B i j = 0 ↔ (B i u = 0 ↔ B j u = 0)) ∧
    ∀ i j : V, ∀ h : H.Adj i j,
      let e : H.edgeSet := ⟨s(i,j),H.mem_edgeSet.mpr h⟩
      A (.inr e) (.inr e) = 0 ↔ (B i u = 0 ↔ B j u = 0) := by
  let B := fun i j : V => A⁻¹ (.inl i) (.inl j)
  have hb : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have sym (i j : V) : B i j = B j i := congrFun (congrFun hb (.inl j)) (.inl i)
  have prop := marked_subdivision_zero_edge_induction H u v huv A hs hp ha hz hd
  have nz : B u v ≠ 0 := prop (fun _ => B u v ≠ 0) (fun h => ⟨h,h⟩)
    (fun _ _ _ _ h => h) u
  have step (i j : V) (h : H.Adj i j)
      (he : A (.inr ⟨s(i,j),H.mem_edgeSet.mpr h⟩) (.inr ⟨s(i,j),H.mem_edgeSet.mpr h⟩) = 0)
      (t : V) : B j t = 0 ↔ B i t = 0 := by
    obtain ⟨c,hc,hc'⟩ := marked_subdivision_inverse_row_scaling H u v huv A hs hp ha hz i j h
      ⟨s(i,j),H.mem_edgeSet.mpr h⟩ rfl he
    unfold B
    rw [hc' (.inl t) (by simp),mul_eq_zero,or_iff_right hc]
  have uv : B v u ≠ 0 := by rwa [sym v]
  have uu : B u u = 0 := hz _
  have vv : B v v = 0 := hz _
  have ev : ∀ i, B i u = 0 ↔ B i v ≠ 0 := by
    apply prop
    · intro _
      simp [uu,vv,uv,nz]
    intro i j h _ he hi
    exact (step i j h he u).trans (hi.trans (not_congr (step i j h he v)).symm)
  have both : ∀ i j, B i j = 0 ↔ (B i u = 0 ↔ B j u = 0) := by
    apply prop
    · intro _
      constructor
      · intro j
        rw [sym u j]
        simp [uu]
      · intro j
        rw [sym v j, ev j]
        simp [uv]
    intro i j h _ he hi k
    rw [step i j h he k,step i j h he u]
    exact hi k
  refine ⟨nz,ev,both,?_⟩
  intro i j h e
  have ai : A (.inr e) (.inl i) ≠ 0 := (hp _ _ (by simp)).mpr (by
    change i ∈ (e : Sym2 V)
    simp [e])
  have aj : A (.inr e) (.inl j) ≠ 0 := (hp _ _ (by simp)).mpr (by
    change j ∈ (e : Sym2 V)
    simp [e])
  rw [← both]
  have a := marked_subdivision_diagonal_from_inverse H u v huv A hs hp ha hz i j h
  change A (.inr e) (.inr e) = -2 * A (.inr e) (.inl i) * A (.inr e) (.inl j) * B i j at a
  rw [a,mul_eq_zero,or_iff_right (mul_ne_zero (mul_ne_zero (by norm_num) ai) aj)]
