import AFTD.Prelude

/-!
# coloring_profile_high_reinsertion

Topic: information   Node: 25d0f105cc9e

Provenance: helper lemma. OP-4255, intermediate alphabet cut law for coloring profiles, motivated by arXiv:2612.29650 §VI. Uses the deletion method of OP-3937.

If the full deletion sum vanishes and the subset sums are bounded above by exp(−r times subset size), then for a partition L,H the sum on L is at most r times the sum over x in H of exp(−r times the number of letters in L outside the neighborhood of x).
-/

theorem coloring_profile_high_reinsertion {q : ℕ} (L H : Finset (Fin q))
    (dh : Disjoint L H) (uh : L ∪ H = Finset.univ)
    (N : Fin q → Finset (Fin q)) (W : Finset (Fin q) → ℝ) (r : ℝ) (hr : 0 < r)
    (hw : W Finset.univ = 0)
    (recW : ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
      W (insert x A) = W A - r * W (A \ N x))
    (up : ∀ A, W A ≤ Real.exp (-((A.card : ℝ)*r))) :
    W L ≤ r * ∑ x ∈ H, Real.exp (-(((L \ N x).card : ℝ)*r)) := by
  have aux (A : Finset (Fin q)) (ha : A ⊆ H) :
      W L - W (L ∪ A) ≤ r * ∑ x ∈ A, Real.exp (-(((L \ N x).card : ℝ)*r)) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      have hn : x ∉ L := fun h => Finset.disjoint_left.mp dh h (ha (Finset.mem_insert_self _ _))
      have hxs : x ∉ L ∪ S := by simp [hn,hx]
      have hsub : L \ N x ⊆ (L ∪ S) \ N x := by
        intro y hy
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h₁,h₂⟩
      have hle := (up ((L ∪ S) \ N x)).trans <| Real.exp_le_exp.mpr <|
        neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hr.le)
      rw [Finset.union_insert,recW _ _ hxs,Finset.sum_insert hx]
      linarith only [mul_le_mul_of_nonneg_left hle hr.le,ih ((Finset.subset_insert x S).trans ha)]
  simpa only [uh,hw,sub_zero] using aux H (Finset.Subset.refl _)
