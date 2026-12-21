import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedSubdivision

/-!
# marked_subdivision_hollow_response_mark

Topic: graphs   Node: 4c0ddb03dc71

Provenance: helper lemma. Helper for OP-4068, proposed here following OP-3804 and the zero inverse diagonal formulation in arXiv:2612.24884, Section 1.

Let H be a finite simple graph with distinct marks u,v. Subdivide each edge once and add uv. Let A be invertible real symmetric with this exact off-diagonal support and B=A⁻¹ with zero diagonal. Use i,j for old vertices and e for a subdivision vertex. Suppose R is symmetric with zero diagonal and AR=diag(d) B. Then R[u,v]=0.
-/

theorem marked_subdivision_hollow_response_mark
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (huv : u ≠ v)
    (A : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ)
    (hs : A.transpose = A)
    (hp : ∀ i j, i ≠ j → (A i j ≠ 0 ↔ (marked_subdivision H u v huv).Adj i j))
    (_ha : IsUnit A) (hz : ∀ i, A⁻¹ i i = 0)
    (R : Matrix (V ⊕ H.edgeSet) (V ⊕ H.edgeSet) ℝ) (rsym : R.transpose = R)
    (rz : ∀ i, R i i = 0) (d : V ⊕ H.edgeSet → ℝ) (resp : A * R = Matrix.diagonal d * A⁻¹) :
    R (.inl u) (.inl v) = 0 := by
  let F := fun i j => A i j * R j i
  have sym (i j) : F i j = F j i := by
    have a : A i j = A j i := congrFun (congrFun hs j) i
    have b : R j i = R i j := congrFun (congrFun rsym i) j
    unfold F
    rw [a,b]
  have row (i) : (∑ j, F i (.inl j)) + (∑ e, F i (.inr e)) = 0 := by
    have h := congrFun (congrFun resp i) i
    rw [Matrix.diagonal_mul] at h
    simpa only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_mul, hz, mul_zero, F] using h
  have off (i j) (h : ¬ (marked_subdivision H u v huv).Adj i j) : F i j = 0 := by
    by_cases e : i = j
    · subst j
      simp [F,rz]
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
      2 * A (.inl u) (.inl v) * R (.inl u) (.inl v) := by
    conv_lhs => enter [2, i, 2, j]; rw [left]
    simp [Finset.sum_add_distrib,Finset.sum_ite_irrel]
    rw [sym (.inl v) (.inl u)]
    have b : R (.inl v) (.inl u) = R (.inl u) (.inl v) :=
      congrFun (congrFun rsym _) _
    unfold F
    rw [b]
    ring
  have rs : (∑ i : V, ∑ e : H.edgeSet, F (.inl i) (.inr e)) =
      (0 : ℝ) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : H.edgeSet, (0 : ℝ) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp_rw [fun i => sym (.inl i) (.inr e)]
        simpa [right] using row (.inr e)
      _ = _ := by simp
  have h := Finset.sum_congr (show (Finset.univ : Finset V) = Finset.univ from rfl) (fun i _ => row (.inl i))
  rw [Finset.sum_add_distrib, ls, rs] at h
  simp only [Finset.sum_const_zero,add_zero] at h
  have hne : (Sum.inl u : V ⊕ H.edgeSet) ≠ Sum.inl v := by simpa using huv
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num)
    ((hp _ _ hne).mpr (.inl ⟨rfl,rfl⟩)))
