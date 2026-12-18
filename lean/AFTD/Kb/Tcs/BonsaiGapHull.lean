import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiBoundedBranchWindow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_gap_hull

Topic: combinatorics   Node: 045bb64858c4

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2257. A step toward recovering all small descendant trees across a gap in subtree sizes, extending bonsai_bounded_branch_window. Experiment 66751.

Suppose U is closed under inclusive descendants for an ancestor order A on Fin n and every vertex outside U has more than k descendants counting itself. For a sample S missing at most k vertices, the number of ancestors in the entire order equals n minus the size of U plus the number of ancestors within U of the intersection of S with U.
-/

theorem bonsai_gap_hull {n : ℕ} {A : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (U S : Finset (Fin n)) (k : ℕ)
    (closed : ∀ x ∈ U, ∀ y, A x y → y ∈ U)
    (big : ∀ x, x ∉ U → k < {y | A x y}.ncard)
    (hs : n-S.card ≤ k) :
    (BonsaiBoundedRoot.hull A Finset.univ S).card =
      n-U.card + (BonsaiBoundedRoot.hull A U (S ∩ U)).card := by
  classical
  have large (x : Fin n) (hx : x ∉ U) : ∃ y ∈ S, A x y := by
    by_contra! h
    have l : {y | A x y} ⊆ (↑(Sᶜ) : Set (Fin n)) := by
      intro y hy
      exact Finset.mem_compl.mpr (fun g => h y g hy)
    have c := (big x hx).trans_le (Set.ncard_le_ncard l)
    rw [Set.ncard_coe_finset,Finset.card_compl,Fintype.card_fin] at c
    exact (not_lt_of_ge hs) c
  have e : BonsaiBoundedRoot.hull A Finset.univ S =
      Uᶜ ∪ BonsaiBoundedRoot.hull A U (S ∩ U) := by
    ext x
    simp only [BonsaiBoundedRoot.hull,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union,Finset.mem_inter,Finset.mem_compl]
    constructor
    · rintro ⟨y,hy,t⟩
      by_cases v : x ∈ U
      · exact .inr ⟨v,y,⟨hy,closed x v y t⟩,t⟩
      exact .inl v
    rintro (hx|⟨_,y,hy,t⟩)
    · exact large x hx
    exact ⟨y,hy.1,t⟩
  have d : Disjoint Uᶜ (BonsaiBoundedRoot.hull A U (S ∩ U)) :=
    disjoint_compl_left.mono_right (Finset.filter_subset _ _)
  rw [e,Finset.card_union_of_disjoint d,Finset.card_compl,Fintype.card_fin]
