import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_nonendpoint_at_most_four_leaf_singleton_coloring

Topic: graphs   Node: 050197208fe4

Provenance: helper lemma.

A center outside both direct edges with at most four incident leaves can be isolated in a valid nontrivial incidence coloring.
-/

private lemma two_direct_nonendpoint_at_most_four_leaf_singleton_coloring_errors_le {H L : Type} (N : H → Finset L) (R : Set H) (B : Set L) (i : H) (s : Finset L)
    (h : ∀ l ∈ N i, ¬(l ∈ B ↔ i ∈ R) → l ∈ s) :
    ImmuneOne2092.errors N R B i ≤ s.card := by
  classical
  unfold ImmuneOne2092.errors
  apply Finset.card_le_card
  intro l hl
  rw [Finset.mem_filter] at hl
  exact h l hl.1 hl.2

theorem two_direct_nonendpoint_at_most_four_leaf_singleton_coloring {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (v a b c d : H) (vc : v ∈ C) (many : 2 ≤ C.card) (small : (N v).card ≤ 4) (av : a ≠ v) (bv : b ≠ v) (cv : c ≠ v) (dv : d ≠ v) : ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C, ImmuneOne2092.errors N R B i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  classical
  obtain ⟨B0, hB0sub, hB0card⟩ := Finset.exists_subset_card_eq (s := N v) (n := (N v).card - 2) (Nat.sub_le _ _)
  have hB0le : B0.card ≤ 2 := by omega
  have hdiff : (N v \ B0).card ≤ 2 := by
    have hcard : (N v \ B0).card = (N v).card - B0.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB0sub]
    omega
  have hexists : ∃ i ∈ C, i ∉ ({v} : Set H) := by
    obtain ⟨i, hiC, j, hjC, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    have h : i ≠ v ∨ j ≠ v := by
      by_contra h
      push Not at h
      exact hij (h.1.trans h.2.symm)
    rcases h with h | h
    · exact ⟨i, hiC, by rwa [Set.mem_singleton_iff]⟩
    · exact ⟨j, hjC, by rwa [Set.mem_singleton_iff]⟩
  refine ⟨{v}, (↑B0 : Set L), ⟨v, vc, rfl⟩, hexists, ?_⟩
  intro i hiC
  have hp1 : ImmuneOne2092.penalty ({v} : Set H) a b i = 0 := by
    rw [ImmuneOne2092.penalty, if_neg]
    intro h
    exact h.2 (by simp [av, bv])
  have hp2 : ImmuneOne2092.penalty ({v} : Set H) c d i = 0 := by
    rw [ImmuneOne2092.penalty, if_neg]
    intro h
    exact h.2 (by simp [cv, dv])
  have herr : ImmuneOne2092.errors N ({v} : Set H) (↑B0 : Set L) i ≤ 2 := by
    by_cases hiv : i = v
    · rw [hiv]
      refine le_trans (two_direct_nonendpoint_at_most_four_leaf_singleton_coloring_errors_le N ({v} : Set H) (↑B0 : Set L) v (N v \ B0) ?_) hdiff
      intro l hl hn
      refine Finset.mem_sdiff.mpr ⟨hl, ?_⟩
      rintro hb
      exact hn (by simp [hb])
    · refine le_trans (two_direct_nonendpoint_at_most_four_leaf_singleton_coloring_errors_le N ({v} : Set H) (↑B0 : Set L) i B0 ?_) hB0le
      intro l hl hn
      by_contra hb
      exact hn (by simp [hb, hiv])
  rw [hp1, hp2]
  omega
