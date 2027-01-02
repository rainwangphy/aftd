import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapEarlySplit

/-!
# kneser_overlap_clique_right

Topic: combinatorics   Node: 1a85839a2cf3

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

For cross-intersecting families P,Q of k-subsets of 2k+s positions with P shifted to the right, each pair A in P and B in Q has a prefix of length j in which the sum of their counts plus s is less than j.
-/

open Finset in
theorem kneser_overlap_clique_right {k s : ℕ} (P Q : Finset (Finset ℕ))
    (p : P ⊆ (range (2*k+s)).powersetCard k)
    (q : Q ⊆ (range (2*k+s)).powersetCard k)
    (cross : ∀ A ∈ P, ∀ B ∈ Q, ¬Disjoint A B)
    (shift : ∀ A ∈ P, ∀ B ⊆ range (2*k+s), B.card = A.card →
      (∀ j ≤ 2*k+s, (B ∩ range j).card ≤ (A ∩ range j).card) → B ∈ P) :
    ∀ A ∈ P, ∀ B ∈ Q, ∃ j ≤ 2*k+s,
      (A ∩ range j).card + (B ∩ range j).card + s < j := by
  intro A ha B hb
  by_contra! fail
  have ca := (mem_powersetCard.mp (p ha)).2
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp (q hb)
  have sz : (range (2*k+s) \ B).card = s + k := by
    rw [card_sdiff_of_subset sb,card_range,cb]
    omega
  obtain ⟨U,V,eq,cu,ord⟩ := kneser_overlap_early_split
    (range (2*k+s) \ B) s (by omega)
  have inc : V ⊆ range (2*k+s) \ B := Subset.trans subset_union_right eq.subset
  have dis : Disjoint U V := disjoint_left.mpr fun x hx hy =>
    (Nat.lt_irrefl x) (ord x hx x hy)
  have cv : V.card = A.card := by
    rw [← eq,card_union_of_disjoint dis,cu] at sz
    omega
  have mem : V ∈ P := by
    refine shift A ha V (Subset.trans inc sdiff_subset) cv ?_
    intro j hj
    by_cases none : V ∩ range j = ∅
    · rw [none,card_empty]
      exact Nat.zero_le _
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr none
    obtain ⟨vv,small⟩ := mem_inter.mp hv
    have sub : U ∪ (V ∩ range j) ⊆ range j \ (B ∩ range j) := by
      intro x hx
      have inside : x ∈ range j := by
        rcases mem_union.mp hx with xu | xv
        · exact mem_range.mpr ((ord x xu v vv).trans (mem_range.mp small))
        · exact (mem_inter.mp xv).2
      have out : x ∈ range (2*k+s) \ B := by
        rw [← eq]
        rcases mem_union.mp hx with xu | xv
        · exact mem_union.mpr (Or.inl xu)
        · exact mem_union.mpr (Or.inr (mem_inter.mp xv).1)
      exact mem_sdiff.mpr ⟨inside, fun h => (mem_sdiff.mp out).2 (mem_inter.mp h).1⟩
    have bound := card_le_card sub
    rw [card_union_of_disjoint (Disjoint.mono_right inter_subset_left dis),cu,
      card_sdiff_of_subset inter_subset_right,card_range] at bound
    have cut := fail j hj
    omega
  exact cross V mem B hb (disjoint_left.mpr fun x hx => (mem_sdiff.mp (inc hx)).2)
