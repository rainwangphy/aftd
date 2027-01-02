import AFTD.Prelude
import AFTD.Kb.Tcs.IsWicket

/-!
# wicket_vertices_card

Topic: combinatorics   Node: 676660787b16

Provenance: formalization of a published result. Source: arXiv:2612.50041 Section 1, line 127

An r-uniform wicket on a type V with decidable equality, with r ≥ 2, spanning two column edges C and three row edges R satisfying is_wicket C R, has exactly 5*r - 6 vertices in the union of its five hyperedges C 0 ∪ C 1 ∪ R 0 ∪ R 1 ∪ R 2.
-/

lemma wicket_vertices_card_inter_two {V : Type*} [DecidableEq V]
    (C : Fin 2 → Finset V) (R : Fin 3 → Finset V)
    (hwicket : is_wicket C R) (i : Fin 3) :
    ((C 0 ∪ C 1) ∩ R i).card = 2 := by
  have hd : Disjoint (C 0 ∩ R i) (C 1 ∩ R i) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hwicket.1
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hd]
  have h0 : (C 0 ∩ R i).card = 1 := by
    rw [Finset.inter_comm]
    exact hwicket.2.2 i 0
  have h1 : (C 1 ∩ R i).card = 1 := by
    rw [Finset.inter_comm]
    exact hwicket.2.2 i 1
  rw [h0, h1]

lemma wicket_vertices_card_inter_union_disjoint {V : Type*} [DecidableEq V]
    {S A B : Finset V} (h : Disjoint A B) :
    (S ∪ A) ∩ B = S ∩ B := by
  rw [Finset.union_inter_distrib_right, (Finset.disjoint_iff_inter_eq_empty.mp h), Finset.union_empty]

/-- An r-uniform wicket spans exactly 5r - 6 vertices. -/
theorem wicket_vertices_card {V : Type*} [DecidableEq V]
    (r : ℕ) (hr : 2 ≤ r)
    (C : Fin 2 → Finset V) (R : Fin 3 → Finset V)
    (hwicket : is_wicket C R)
    (hC : ∀ j, (C j).card = r) (hR : ∀ i, (R i).card = r) :
    (C 0 ∪ C 1 ∪ R 0 ∪ R 1 ∪ R 2).card = 5 * r - 6 := by
  have hC_disj : Disjoint (C 0) (C 1) := hwicket.1
  have hC_card : (C 0 ∪ C 1).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hC_disj, hC 0, hC 1]
    ring
  have hR0_inter : ((C 0 ∪ C 1) ∩ R 0).card = 2 :=
    wicket_vertices_card_inter_two C R hwicket 0
  have hR1_inter : ((C 0 ∪ C 1 ∪ R 0) ∩ R 1).card = 2 := by
    rw [wicket_vertices_card_inter_union_disjoint (hwicket.2.1 0 1 (by decide))]
    exact wicket_vertices_card_inter_two C R hwicket 1
  have hR2_inter : ((C 0 ∪ C 1 ∪ R 0 ∪ R 1) ∩ R 2).card = 2 := by
    rw [wicket_vertices_card_inter_union_disjoint (hwicket.2.1 1 2 (by decide))]
    rw [wicket_vertices_card_inter_union_disjoint (hwicket.2.1 0 2 (by decide))]
    exact wicket_vertices_card_inter_two C R hwicket 2
  have eq0 : (C 0 ∪ C 1 ∪ R 0).card + ((C 0 ∪ C 1) ∩ R 0).card =
      (C 0 ∪ C 1).card + (R 0).card :=
    Finset.card_union_add_card_inter (C 0 ∪ C 1) (R 0)
  have eq1 : (C 0 ∪ C 1 ∪ R 0 ∪ R 1).card + ((C 0 ∪ C 1 ∪ R 0) ∩ R 1).card =
      (C 0 ∪ C 1 ∪ R 0).card + (R 1).card :=
    Finset.card_union_add_card_inter (C 0 ∪ C 1 ∪ R 0) (R 1)
  have eq2 : (C 0 ∪ C 1 ∪ R 0 ∪ R 1 ∪ R 2).card + ((C 0 ∪ C 1 ∪ R 0 ∪ R 1) ∩ R 2).card =
      (C 0 ∪ C 1 ∪ R 0 ∪ R 1).card + (R 2).card :=
    Finset.card_union_add_card_inter (C 0 ∪ C 1 ∪ R 0 ∪ R 1) (R 2)
  have hr0 := hR 0
  have hr1 := hR 1
  have hr2 := hR 2
  omega
