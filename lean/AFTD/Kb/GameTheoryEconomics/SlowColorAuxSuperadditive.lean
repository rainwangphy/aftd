import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxUpper
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply

/-!
# slow_color_aux_superadditive

Topic: combinatorial_games   Node: 6cd658b2d74f

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

On disjoint subsets A and B of an induced state S, the sum of their ordinary slow-color scores is at most the score of S.
-/

open Finset in
theorem slow_color_aux_superadditive {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B S : Finset V) (sa : A ⊆ S) (sb : B ⊆ S) (dis : Disjoint A B)
    (n l u : ℕ) (ha : A.card ≤ n) (hb : B.card ≤ l) (hs : S.card ≤ u) :
    sumColorCost.aux G n A ha + sumColorCost.aux G l B hb ≤ sumColorCost.aux G u S hs := by
  classical
  induction n generalizing A S u with
  | zero =>
    rw [sumColorCost.aux.eq_1,zero_add]
    exact slow_color_aux_mono G _ _ _ _ sb hb hs
  | succ n ih =>
    by_cases e : A = ∅
    · rw [sumColorCost.aux.eq_2,if_pos e,zero_add]
      exact slow_color_aux_mono G _ _ _ _ sb hb hs
    obtain ⟨M,hm,me,top⟩ := slow_color_aux_upper G A n ha (nonempty_iff_ne_empty.mpr e)
    obtain ⟨I,v,hv,im,ie,ii,bot⟩ := slow_color_aux_reply G S M (hm.trans sa) u hs
    have sm : (A \ I).card ≤ n := by
      have := card_lt_card (sdiff_ssubset (im.trans hm) (ie me))
      omega
    have b : B ⊆ S \ I := by
      intro y hy
      exact mem_sdiff.mpr ⟨sb hy,fun h => disjoint_left.mp dis (hm (im h)) hy⟩
    have a := top I im (ie me) ii sm
    have z := ih _ _ (sdiff_subset_sdiff sa Subset.rfl) b
      (disjoint_left.mpr (fun _ h => disjoint_left.mp dis (mem_sdiff.mp h).1)) v sm hv
    omega
