import AFTD.Prelude
import AFTD.Kb.Tcs.IsDoubleOccurrenceWord
import AFTD.Kb.Tcs.RibbonBouquetCutsSeparate

/-!
# ribbon_bouquet_arc_ends_parity_eq_one_iff_separate

Topic: graphs   Node: 1f073e0639fb

Provenance: helper lemma. arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Proof of Theorem 3.1

For a function w : Fin (2 * n) → Fin n satisfying is_double_occurrence_word w, two cut positions i, j : Fin (2 * n + 1), and an edge e : Fin n, the cardinality modulo 2 (in ZMod 2) of the set of indices k : Fin (2 * n) satisfying min i.val j.val ≤ k.val and k.val < max i.val j.val and w k = e is equal to 1 if and only if ribbon_bouquet_cuts_separate w i j e holds.
-/

/-- For a double-occurrence word, the arc count parity is 1 iff the cuts separate the edge ends. -/
theorem ribbon_bouquet_arc_ends_parity_eq_one_iff_separate {n : ℕ} (w : Fin (2 * n) → Fin n)
    (hw : is_double_occurrence_word w) (i j : Fin (2 * n + 1)) (e : Fin n) :
    (((Finset.univ.filter (fun k : Fin (2 * n) =>
      min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e)).card : ZMod 2) = 1) ↔
    ribbon_bouquet_cuts_separate w i j e := by
  -- For a natural number `c ≤ 2`, its image in `ZMod 2` is `1` exactly when `c = 1`.
  have key : ∀ c : ℕ, c ≤ 2 → ((c : ZMod 2) = 1 ↔ c = 1) := by
    intro c hc
    interval_cases c
    · simp
    · simp
    · decide
  -- The counted set is contained in the two occurrences of `e`, so has at most 2 elements.
  have hbound : (Finset.univ.filter (fun k : Fin (2 * n) =>
      min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e)).card ≤ 2 := by
    have hsub : (Finset.univ.filter (fun k : Fin (2 * n) =>
        min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e)) ⊆
        (Finset.univ.filter (fun k : Fin (2 * n) => w k = e)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.2.2
    calc (Finset.univ.filter (fun k : Fin (2 * n) =>
        min i.val j.val ≤ k.val ∧ k.val < max i.val j.val ∧ w k = e)).card
        ≤ (Finset.univ.filter (fun k : Fin (2 * n) => w k = e)).card := Finset.card_le_card hsub
      _ = 2 := hw e
  simp only [ribbon_bouquet_cuts_separate]
  exact key _ hbound
