import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision

/-!
# marked_subdivision_inverse_mark_entry

Topic: graphs   Node: c346ed399c44

Provenance: original. Related work: OP-4068, proposed in AFTD following OP-3804 and the zero inverse diagonal formulation of property (P) in arXiv:2612.24884, Section 1.

Let V be a finite type with decidable equality and H a simple graph on V with decidable adjacency. Let u and v be distinct vertices. On the index type V ⊕ H.edgeSet for the marked subdivision (subdivide every edge once and add uv), let A be a real square matrix with A.transpose = A, with A[p,q] nonzero exactly on adjacent pairs for p ≠ q, with IsUnit A and with all entries of the diagonal of A⁻¹ zero. Write B=A⁻¹ and regard original vertices as left summands. Then 2 A[u,v] B[u,v] = |V| − |H.edgeSet|, with subtraction in the reals.
-/

theorem marked_subdivision_inverse_mark_entry
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0) :
    2 * A (.inl u) (.inl v) * A⁻¹ (.inl u) (.inl v) =
      (Fintype.card V : ℝ) - (Fintype.card H.edgeSet : ℝ) := by
  let F := fun i j => A i j * A⁻¹ j i
  have hb : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have sym (i j) : F i j = F j i := by
    have a : A i j = A j i := congrFun (congrFun hs j) i
    have b : A⁻¹ j i = A⁻¹ i j := congrFun (congrFun hb i) j
    unfold F
    rw [a,b]
  have row (i) : (∑ j, F i (.inl j)) + (∑ e, F i (.inr e)) = 1 := by
    have h := congrFun (congrFun (A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha)) i) i
    simpa only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply_eq, F] using h
  have off (i j) (h : ¬ (marked_subdivision H u v huv).Adj i j) : F i j = 0 := by
    by_cases e : i = j
    · subst j
      simp [F,hz]
    have a := not_ne_iff.mp (mt (hp i j e).mp h)
    simp [F,a]
  have right (e f : H.edgeSet) : F (.inr e) (.inr f) = 0 := off _ _ (by exact id)
  have left (i j : V) : F (.inl i) (.inl j) =
      (if i=u then if j=v then F (.inl u) (.inl v) else 0 else 0) +
      (if i=v then if j=u then F (.inl v) (.inl u) else 0 else 0) := by
    by_cases h : (i=u ∧ j=v) ∨ (i=v ∧ j=u)
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [huv,Ne.symm huv]
    · rw [off (.inl i) (.inl j) h]
      split_ifs <;> grind
  have ls : (∑ i : V, ∑ j : V, F (.inl i) (.inl j)) =
      2 * A (.inl u) (.inl v) * A⁻¹ (.inl u) (.inl v) := by
    conv_lhs => enter [2, i, 2, j]; rw [left]
    simp [Finset.sum_add_distrib,Finset.sum_ite_irrel]
    rw [sym (.inl v) (.inl u)]
    have b : A⁻¹ (.inl v) (.inl u) = A⁻¹ (.inl u) (.inl v) :=
      congrFun (congrFun hb _) _
    unfold F
    rw [b]
    ring
  have rs : (∑ i : V, ∑ e : H.edgeSet, F (.inl i) (.inr e)) =
      (Fintype.card H.edgeSet : ℝ) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : H.edgeSet, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp_rw [fun i => sym (.inl i) (.inr e)]
        simpa [right] using row (.inr e)
      _ = _ := by simp
  have h := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun i _ => row (.inl i))
  rw [Finset.sum_add_distrib, ls, rs] at h
  simpa using eq_sub_of_add_eq h
