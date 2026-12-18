import AFTD.Prelude

/-!
# graph_property_p_zero_inverse_block_bound

Topic: graphs   Node: 01f9a61788ff

Provenance: helper lemma. Rank step for OP-3804, arXiv:2612.24884 Conjecture 2. The zero inverse block forces zero diagonal entries on all the constrained rows.

Let A be a real symmetric invertible matrix indexed by a finite set V, with zero diagonal in its inverse. Suppose S and T are disjoint subsets of V, every off-diagonal nonzero entry in each row indexed by S is in a column indexed by T, and the whole T by T principal block of the inverse is zero. Then the cardinality of S is at most the cardinality of T.
-/

theorem graph_property_p_zero_inverse_block_bound
    {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (hs : A.transpose = A) (hu : IsUnit A) (hd : ∀ i, A⁻¹ i i = 0)
    (S T : Finset V) (hdis : ∀ i ∈ S, i ∉ T)
    (hsup : ∀ i ∈ S, ∀ j, i ≠ j → A i j ≠ 0 → j ∈ T)
    (hz : ∀ i ∈ T, ∀ j ∈ T, A⁻¹ i j = 0) :
    S.card ≤ T.card := by
  have hAB := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  have sym : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  have zero : ∀ x ∈ S, A x x = 0 := by
    intro x hx
    by_contra h
    have vanish (y : V) (hy : y ∈ T) : A⁻¹ y x = 0 := by
      have ne : x ≠ y := by rintro rfl; exact hdis x hx hy
      have e := congrArg (fun M : Matrix V V ℝ => M x y) hAB
      simp only [Matrix.mul_apply, Matrix.one_apply, if_neg ne] at e
      rw [Finset.sum_eq_single x] at e
      · have t : A⁻¹ y x = A⁻¹ x y := congrArg (fun M : Matrix V V ℝ => M x y) sym
        exact t.trans ((mul_eq_zero.mp e).resolve_left h)
      · intro j _ hj
        by_cases w : A x j = 0
        · rw [w,zero_mul]
        rw [hz j (hsup x hx j (Ne.symm hj) w) y hy, mul_zero]
      · simp
    have e := congrArg (fun M : Matrix V V ℝ => M x x) hAB
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at e
    apply one_ne_zero (α := ℝ)
    rw [← e]
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : x = j
    · subst j; rw [hd, mul_zero]
    by_cases w : A x j = 0
    · rw [w,zero_mul]
    rw [vanish j (hsup x hx j he w),mul_zero]
  let C : Matrix S T ℝ := Matrix.of fun i j => A i.val j.val
  let D : Matrix T S ℝ := Matrix.of fun i j => A⁻¹ i.val j.val
  have prod : C * D = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : T, A i.val k.val * A⁻¹ k.val j.val) = _
    rw [Finset.sum_coe_sort T (fun k : V => A i.val k * A⁻¹ k j.val)]
    have e := congrArg (fun M : Matrix V V ℝ => M i.val j.val) hAB
    simp only [Matrix.mul_apply, Matrix.one_apply, Subtype.val_inj] at e
    rw [Matrix.one_apply, ← e]
    apply Finset.sum_subset (Finset.subset_univ T)
    intro k _ hk
    by_cases he : i.val = k
    · subst k; rw [zero i.val i.property,zero_mul]
    have w : A i.val k = 0 := by
      by_contra hf
      exact hk (hsup i.val i.property k he hf)
    rw [w,zero_mul]
  have bound := (Matrix.rank_mul_le_left C D).trans C.rank_le_card_width
  simpa only [prod, Matrix.rank_one, Fintype.card_coe] using bound
