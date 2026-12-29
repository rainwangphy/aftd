import AFTD.Prelude

/-!
# balanced_colored_pair_proposals

Topic: fair_division   Node: b0bf3dfd61b1

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See types.md, experiment 90070 and the reduction of ef1_two_types_arbitrary_values by population residues. Two-token adjustment step for balanced_ef_one_one_five_types.

For a positive number n of agents and 2n tokens in colors of size at most n, give every agent symmetric real scores on token pairs. The tokens can be partitioned into n ordered pairs of distinct colors, one per agent. Every agent can keep its first token and choose some second token of a different color, possibly used elsewhere, to score at least as highly as on every actual pair.
-/

open Finset

namespace Match2T3290

lemma choosePrimaries {n : ℕ} {B : Type*} [Fintype B]
    (hB : Fintype.card B = 2 * n) (p : Fin n → B → ℝ) :
    ∃ X : Fin n → B, Function.Injective X ∧
      ∀ i y, (∀ k, X k ≠ y) → p i y ≤ p i (X i) := by
  classical
  let D := (univ : Finset (Fin n → B)).filter Function.Injective
  have hD : D.Nonempty := by
    obtain ⟨e⟩ : Nonempty (Fin n ↪ B) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hB]; omega)
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, e.injective⟩⟩
  obtain ⟨X, hX, hmax⟩ := exists_max_image D (fun f => ∑ i, p i (f i)) hD
  have hx : Function.Injective X := (mem_filter.mp hX).2
  refine ⟨X, hx, ?_⟩
  intro i y hy
  by_contra! h
  let f : Fin n → B := fun j => if j = i then y else X j
  have hf : Function.Injective f := by
    intro j k hjk
    by_cases hj : j = i
    · by_cases hk : k = i
      · exact hj.trans hk.symm
      · exact (hy k (by simpa [f, hj, hk] using hjk.symm)).elim
    · by_cases hk : k = i
      · exact (hy j (by simpa [f, hj, hk] using hjk)).elim
      · exact hx (by simpa [f, hj, hk] using hjk)
  apply (not_lt_of_ge (hmax f (mem_filter.mpr ⟨mem_univ _, hf⟩)))
  refine sum_lt_sum ?_ ⟨i, mem_univ _, by simpa [f] using h⟩
  intro j _
  by_cases hj : j = i
  · subst j
    simpa [f] using h.le
  · simp [f, hj]

lemma matchSecondaries {n : ℕ} {B L : Type*} [Fintype B] [DecidableEq L]
    (hB : Fintype.card B = 2 * n) (c : B → L)
    (hc : ∀ a : L, (univ.filter fun b : B => c b = a).card ≤ n)
    (X : Fin n → B) (hx : Function.Injective X) :
    ∃ Y : Fin n → B, Function.Bijective (Sum.elim X Y) ∧
      (∀ i, c (X i) ≠ c (Y i)) ∧ (∀ i k, X k ≠ Y i) := by
  classical
  let R := (univ : Finset B) \ (univ.image X)
  let T : Fin n → Finset B := fun i => R.filter (fun y => c (X i) ≠ c y)
  have hR : R.card = n := by
    dsimp only [R]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hB,
      card_image_of_injective _ hx, card_univ, Fintype.card_fin]; omega
  have hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion T).card := by
    intro s
    let U := s.biUnion T
    let F := R \ U
    have hu : U ⊆ R := by
      intro y hy
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp hi).1
    have count : F.card + U.card = n :=
      (card_sdiff_add_card_eq_card hu).trans hR
    change s.card ≤ U.card
    by_contra! h
    have hs : s.card ≤ n := by simpa using (card_le_univ s)
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < F.card by omega)
    have same : ∀ k ∈ s, ∀ y ∈ F, c (X k) = c y := by
      intro k hk y hy
      obtain ⟨hr, hn⟩ := mem_sdiff.mp hy
      by_contra ne
      exact hn (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨hr, ne⟩⟩)
    have dis : Disjoint (s.image X) F := by
      refine disjoint_left.mpr ?_
      intro y hy hf
      obtain ⟨k, _, rfl⟩ := mem_image.mp hy
      exact (mem_sdiff.mp (mem_sdiff.mp hf).1).2
        (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
    have sub : s.image X ∪ F ⊆ univ.filter (fun b : B => c b = c d) := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
        exact same k hk d hd
      · exact (same i hi y hy).symm.trans (same i hi d hd)
    have upper := (card_le_card sub).trans (hc (c d))
    rw [card_union_of_disjoint dis, card_image_of_injective _ hx] at upper
    omega
  obtain ⟨Y, hy, hyt⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have sep : ∀ i k, X k ≠ Y i := by
    intro i k he
    exact (mem_sdiff.mp (mem_filter.mp (hyt i)).1).2
      (mem_image.mpr ⟨k, mem_univ _, he⟩)
  refine ⟨Y, ?_, fun i => (mem_filter.mp (hyt i)).2, sep⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_sum, Fintype.card_fin, hB]; omega⟩
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (hx hab)
    | inr j => exact (sep j i hab).elim
  | inr i =>
    cases b with
    | inl j => exact (sep i j hab.symm).elim
    | inr j => exact congrArg Sum.inr (hy hab)

end Match2T3290

theorem balanced_colored_pair_proposals (n : ℕ) (hn : 0 < n)
    {B L : Type*} [Fintype B] [DecidableEq L]
    (hB : Fintype.card B = 2 * n) (c : B → L)
    (hc : ∀ a : L, (univ.filter fun b : B => c b = a).card ≤ n)
    (w : Fin n → B → B → ℝ) (hsym : ∀ i x y, w i x y = w i y x) :
    ∃ X Y : Fin n → B, Function.Bijective (Sum.elim X Y) ∧
      (∀ i, c (X i) ≠ c (Y i)) ∧
      ∀ i, ∃ z : B, c z ≠ c (X i) ∧ ∀ j, w i (X j) (Y j) ≤ w i (X i) z := by
  classical
  have best : ∀ i x, ∃ z : B, c z ≠ c x ∧
      ∀ y, c y ≠ c x → w i x y ≤ w i x z := by
    intro i x
    have hne : (univ.filter fun y : B => c y ≠ c x).Nonempty := by
      by_contra h
      have sub : (univ : Finset B) ⊆ univ.filter (fun y => c y = c x) := by
        intro y hy
        refine mem_filter.mpr ⟨hy, ?_⟩
        by_contra ne
        exact h ⟨y, mem_filter.mpr ⟨hy, ne⟩⟩
      have hbound := (card_le_card sub).trans (hc (c x))
      rw [card_univ, hB] at hbound
      omega
    obtain ⟨z, hz, top⟩ := exists_max_image _ (w i x) hne
    exact ⟨z, (mem_filter.mp hz).2, fun y hy => top y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩
  choose z hz top using best
  let p : Fin n → B → ℝ := fun i x => w i x (z i x)
  obtain ⟨X, hx, maxp⟩ := Match2T3290.choosePrimaries hB p
  obtain ⟨Y, cover, diff, sep⟩ := Match2T3290.matchSecondaries hB c hc X hx
  refine ⟨X, Y, cover, diff, ?_⟩
  intro i
  refine ⟨z i (X i), hz i (X i), ?_⟩
  intro j
  calc
    w i (X j) (Y j) = w i (Y j) (X j) := hsym _ _ _
    _ ≤ p i (Y j) := top i (Y j) (X j) (diff j)
    _ ≤ w i (X i) (z i (X i)) := maxp i (Y j) (sep j)
