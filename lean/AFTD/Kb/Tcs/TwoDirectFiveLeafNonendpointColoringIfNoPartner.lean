import AFTD.Prelude
import AFTD.Kb.Tcs.RankThreeFiveLeafRowHasUncoveredTriple
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# two_direct_five_leaf_nonendpoint_coloring_if_no_partner

Topic: graphs   Node: 18ed6174df0d

Provenance: helper lemma.

A five-leaf center outside the two direct edges can be isolated by a valid nontrivial incidence coloring if no other center contains all five leaves.
-/

open Finset
open scoped Classical
set_option maxHeartbeats 1000000

theorem two_direct_five_leaf_nonendpoint_coloring_if_no_partner
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) (v a b c d : H) (vc : v ∈ C)
    (many : 2 ≤ C.card) (degree : (N v).card = 5)
    (rank : ∀ l, (C.filter (fun i => l ∈ N i)).card ≤ 3)
    (no_partner : ∀ w ∈ C, w ≠ v → ¬ N v ⊆ N w)
    (av : a ≠ v) (bv : b ≠ v) (cv : c ≠ v) (dv : d ≠ v) :
    ∃ (R : Set H) (B : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧
      ∀ i ∈ C, ImmuneOne2092.errors N R B i +
        ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  classical
  obtain ⟨T, sub, tc, avoid⟩ := rank_three_five_leaf_row_has_uncovered_triple C N v vc degree rank no_partner
  let R : Set H := {v}
  let B : Set L := T
  have epos : 0 < (C.erase v).card := by
    have eq := Finset.card_erase_add_one vc
    omega
  obtain ⟨w, we⟩ := Finset.card_pos.mp epos
  have wmem := Finset.mem_erase.mp we
  refine ⟨R, B, ⟨v, vc, by simp [R]⟩, ⟨w, wmem.2, by simpa [R] using wmem.1⟩, ?_⟩
  intro i ic
  have penalty1 : ImmuneOne2092.penalty R a b i = 0 := by simp [ImmuneOne2092.penalty, R, av, bv]
  have penalty2 : ImmuneOne2092.penalty R c d i = 0 := by simp [ImmuneOne2092.penalty, R, cv, dv]
  simp only [penalty1, penalty2, Nat.add_zero]
  by_cases iv : i = v
  · subst i
    have eq : (N v).filter (fun l => ¬(l ∈ B ↔ v ∈ R)) = N v \ T := by
      ext l; simp [B, R]
    have counts := Finset.card_sdiff_add_card_eq_card sub
    have result : ((N v).filter (fun l => ¬(l ∈ B ↔ v ∈ R))).card ≤ 2 := by
      rw [eq]; omega
    unfold ImmuneOne2092.errors
    convert result using 3

  · have sn : N i ∩ T ⊆ T := Finset.inter_subset_right
    have ne : N i ∩ T ≠ T := by
      intro eq
      apply avoid i ic iv
      intro l lt
      have : l ∈ N i ∩ T := by rw [eq]; exact lt
      exact (Finset.mem_inter.mp this).1
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sn, ne⟩)
    have eq : (N i).filter (fun l => ¬(l ∈ B ↔ i ∈ R)) = N i ∩ T := by
      ext l; simp [B, R, iv]
    have result : ((N i).filter (fun l => ¬(l ∈ B ↔ i ∈ R))).card ≤ 2 := by
      rw [eq]; omega
    unfold ImmuneOne2092.errors
    convert result using 3
