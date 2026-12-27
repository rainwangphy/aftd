import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.Tcs.SimpleGraphIsDegenerate
import AFTD.Kb.GameTheoryEconomics.SlowColorHalfChallengeLift
import AFTD.Kb.GameTheoryEconomics.SlowColorIndependentLayer
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# sum_color_cost_degenerate_of_half_challenge

Topic: combinatorial_games   Node: 9a7adf7a2d00

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

The half-point challenge on nearly tight induced states would imply the sharp slow-coloring bound for every k-degenerate graph.
-/

open Finset in
theorem sum_color_cost_degenerate_of_half_challenge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : simple_graph_is_degenerate G k)
    (safe : ∀ W D : Finset V, D ⊆ W → D.card ≤ k →
    2 * sumColorCost.aux G W.card W le_rfl ≤ (k+2)*W.card →
    (k+2)*W.card < 2 * sumColorCost.aux G W.card W le_rfl + D.card →
    ∃ P : Finset V → ℕ, P W ≤ (k+2)*W.card ∧
    (∀ T ⊆ W, ∀ M ⊆ T, M.Nonempty →
      ∃ I : Finset V, I ⊆ M ∧ I.Nonempty ∧ G.IsIndepSet (I : Set V) ∧
        2*M.card + P (T \ I) ≤ P T) ∧
    (∀ T ⊆ W, ∀ M ⊆ T,
      ∃ I : Finset V, I ⊆ M ∧ G.IsIndepSet (I : Set V) ∧
        (if Disjoint I D then
          ∀ n : ℕ, ∀ h : (T \ I).card ≤ n,
            2*M.card + 2 * sumColorCost.aux G n (T \ I) h ≤ P T
         else 2*M.card + 1 + P (T \ I) ≤ P T))) :
    2 * sumColorCost G ≤ (k+2) * Fintype.card V := by
  classical
  have main (S : Finset V) :
      2 * sumColorCost.aux G S.card S le_rfl ≤ (k+2)*S.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases e : S = ∅
      · subst S; simp [sumColorCost.aux]
      obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr e
      obtain ⟨a,ha,deg⟩ := hk (S : Set V) ⟨b,hb⟩
      change a ∈ S at ha
      let W := S \ {a}
      let D := S.filter (fun y => G.Adj a y)
      have sub : W ⊆ S := sdiff_subset
      have na : a ∉ W := by simp [W]
      have ds : D ⊆ S := filter_subset _ _
      have dh : D ⊆ W := by
        intro y hy
        have hy' := mem_filter.mp hy
        exact mem_sdiff.mpr ⟨hy'.1,by simpa using hy'.2.ne.symm⟩
      have dk : D.card ≤ k := by
        have eq : (D : Set V) = (S : Set V) ∩ G.neighborSet a := by
          ext x; simp [D,SimpleGraph.mem_neighborSet]
        rw [← eq] at deg
        simpa using deg
      have hN : ∀ x ∈ S, G.Adj x a → x ∈ D :=
        fun x hx h => mem_filter.mpr ⟨hx,h.symm⟩
      have sc : W.card + 1 = S.card := by
        simpa [W] using card_sdiff_add_card_eq_card (singleton_subset_iff.mpr ha)
      have prev := ih W ⟨sub,fun h => na (h ha)⟩
      by_cases near : (k+2)*W.card < 2 * sumColorCost.aux G W.card W le_rfl + D.card
      · obtain ⟨P,pt,op,ch⟩ := safe W D dh dk prev near
        have eq : insert a W = S := by
          ext x
          by_cases hx : x = a
          · subst x; simp [ha]
          · simp [W,hx]
        have len : (insert a W).card ≤ S.card := by rw [eq]
        have step := slow_color_half_challenge_lift G W D a na
          (fun x hx => hN x (sub hx)) P op ch S.card W Subset.rfl len
        simp only [eq,inter_eq_right.mpr dh] at step
        nlinarith only [step,pt,dk,congrArg ((k+2) * ·) sc]
      · have dis : Disjoint ({a} : Finset V) D :=
          disjoint_left.mpr (by intro x hx; rw [mem_singleton.mp hx]; exact fun h => na (dh h))
        have deg' : ∀ x ∈ ({a} : Finset V), (D.filter fun y => G.Adj y x).card ≤ D.card :=
          fun _ _ => card_le_card (filter_subset _ _)
        have cover : ∀ x ∈ ({a} : Finset V), ∀ y ∈ S, G.Adj y x → y ∈ D := by
          intro x hx; rw [mem_singleton.mp hx]; exact hN
        have layer := slow_color_independent_layer G {a} D D.card 1 (by decide)
          (by simp [SimpleGraph.IsIndepSet]) dis deg' S.card S le_rfl cover W.card le_rfl
        rw [inter_eq_right.mpr (singleton_subset_iff.mpr ha),card_singleton] at layer
        have f : sumColorCost.aux G S.card S le_rfl ≤
            sumColorCost.aux G W.card W le_rfl + (1+D.card) := by
          simpa [W] using layer
        nlinarith only [f, le_of_not_gt near, dk, congrArg ((k+2) * ·) sc]
  simpa only [sumColorCost,card_univ] using main univ
