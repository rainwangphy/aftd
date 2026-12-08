import AFTD.Prelude
import AFTD.Kb.Tcs.RibbonBouquetPrefixVec

/-!
# ribbon_bouquet_prefix_add_eq_arc_ends_parity

Topic: graphs   Node: feeb7cc5f3e4

Provenance: helper lemma. arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Proof of Theorem 3.1

For a function w : Fin (2 * n) → Fin n, two cut positions i, j : Fin (2 * n + 1), and an edge e : Fin n, the e-th coordinate of (ribbon_bouquet_prefix_vec w i + ribbon_bouquet_prefix_vec w j) equals the cardinality modulo 2 (in ZMod 2) of the set of indices k : Fin (2 * n) satisfying min i.val j.val ≤ k.val and k.val < max i.val j.val and w k = e.
-/

private lemma ribbon_bouquet_prefix_add_eq_arc_ends_parity_arith (a b c : ℕ) :
    ((if c < a then (1 : ZMod 2) else 0) + (if c < b then 1 else 0)) =
      (if min a b ≤ c ∧ c < max a b then (1 : ZMod 2) else 0) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    by_cases hca : c < a
    · have hcb : c < b := by omega
      have hnac : ¬ a ≤ c := by omega
      simp [hca, hcb, hnac]
      decide
    · by_cases hcb : c < b
      · have hac : a ≤ c := by omega
        simp [hca, hcb, hac]
      · have hac : a ≤ c := by omega
        simp [hca, hcb, hac]
  · rw [min_eq_right hba, max_eq_left hba]
    by_cases hcb : c < b
    · have hca : c < a := by omega
      have hnb : ¬ b ≤ c := by omega
      simp [hca, hcb, hnb]
      decide
    · by_cases hca : c < a
      · have hbc : b ≤ c := by omega
        simp [hca, hcb, hbc]
      · have hbc : b ≤ c := by omega
        simp [hca, hcb, hbc]

private lemma ribbon_bouquet_prefix_add_eq_arc_ends_parity_point {n : ℕ} (w : Fin (2 * n) → Fin n)
    (i j : Fin (2 * n + 1)) (k : Fin (2 * n)) (e : Fin n) :
    ((if k.val < i.val ∧ w k = e then (1 : ZMod 2) else 0) +
      (if k.val < j.val ∧ w k = e then 1 else 0)) =
      (if min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e then
        (1 : ZMod 2) else 0) := by
  by_cases hwe : w k = e
  · simpa [hwe] using ribbon_bouquet_prefix_add_eq_arc_ends_parity_arith i.val j.val k.val
  · simp [hwe]

private lemma ribbon_bouquet_prefix_add_eq_arc_ends_parity_card_filter_eq_sum
    {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ZMod 2) =
      ∑ a, (if p a then (1 : ZMod 2) else 0) := by
  rw [Finset.card_filter]
  simp

/-- The e-th coordinate of p_i + p_j is the parity of occurrences of e in the boundary arc between gaps i and j. -/
theorem ribbon_bouquet_prefix_add_eq_arc_ends_parity {n : ℕ} (w : Fin (2 * n) → Fin n)
    (i j : Fin (2 * n + 1)) (e : Fin n) :
    (ribbon_bouquet_prefix_vec w i + ribbon_bouquet_prefix_vec w j) e =
      ((Finset.univ.filter (fun k : Fin (2 * n) =>
        min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e)).card : ZMod 2) := by
  simp only [ribbon_bouquet_prefix_vec, Pi.add_apply]
  rw [ribbon_bouquet_prefix_add_eq_arc_ends_parity_card_filter_eq_sum
        (fun k : Fin (2 * n) => k.val < i.val ∧ w k = e),
      ribbon_bouquet_prefix_add_eq_arc_ends_parity_card_filter_eq_sum
        (fun k : Fin (2 * n) => k.val < j.val ∧ w k = e)]
  rw [← Finset.sum_add_distrib]
  rw [ribbon_bouquet_prefix_add_eq_arc_ends_parity_card_filter_eq_sum
        (fun k : Fin (2 * n) =>
          min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e)]
  congr 1
  ext k
  exact ribbon_bouquet_prefix_add_eq_arc_ends_parity_point w i j k e
