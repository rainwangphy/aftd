import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply

/-!
# slow_color_aux_mono

Topic: combinatorial_games   Node: 0eef04508ccb

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

The ordinary game on an induced subset costs at most the game on a superset, independently of the adequate recursion budgets.
-/

open Finset in
theorem slow_color_aux_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (n l : ℕ) (T S : Finset V) (hs : T ⊆ S) (ht : T.card ≤ n) (hl : S.card ≤ l) :
    sumColorCost.aux G n T ht ≤ sumColorCost.aux G l S hl := by
  classical
  induction n generalizing T S l with
  | zero => simp [sumColorCost.aux]
  | succ n ih =>
    by_cases e : T = ∅
    · subst T; simp [sumColorCost.aux]
    obtain ⟨M,hm,me,up⟩ := slow_color_aux_upper G T n ht (nonempty_iff_ne_empty.mpr e)
    obtain ⟨I,u,hu,hi,ie,ii,dn⟩ := slow_color_aux_reply G S M (hm.trans hs) l hl
    have sm : (T \ I).card ≤ n := by
      have lt := card_lt_card (sdiff_ssubset (hi.trans hm) (ie me))
      omega
    exact (up I hi (ie me) ii sm).trans
      ((Nat.add_le_add_left (ih u _ _ (sdiff_subset_sdiff hs Subset.rfl) sm hu) _).trans dn)
