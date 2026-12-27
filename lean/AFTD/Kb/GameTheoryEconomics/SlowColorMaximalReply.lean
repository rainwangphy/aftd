import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono

/-!
# slow_color_maximal_reply

Topic: combinatorial_games   Node: 1dcdc24a40b6

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

On any set of marks, including the empty set, an optimal-budget reply may be chosen maximal among independent subsets of the marks.
-/

open Finset in
theorem slow_color_maximal_reply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W A : Finset V) (ha : A ⊆ W) (l : ℕ) (hl : W.card ≤ l) :
    ∃ I : Finset V, I ⊆ A ∧ (A.Nonempty → I.Nonempty) ∧ G.IsIndepSet (I : Set V) ∧
      (∀ y ∈ A, y ∉ I → ∃ z ∈ I, G.Adj y z) ∧
      A.card + sumColorCost.aux G (W \ I).card (W \ I) le_rfl ≤ sumColorCost.aux G l W hl := by
  classical
  obtain ⟨J,u,hu,hj,je,jj,price⟩ := slow_color_aux_reply G W A ha l hl
  let R := A.powerset.filter (fun I => J ⊆ I ∧ G.IsIndepSet (I : Set V))
  have jR : J ∈ R := mem_filter.mpr ⟨mem_powerset.mpr hj,Subset.rfl,jj⟩
  obtain ⟨I,ri,top⟩ := exists_max_image R card ⟨J,jR⟩
  obtain ⟨ip,ji,ii⟩ := mem_filter.mp ri
  have ia := mem_powerset.mp ip
  refine ⟨I,ia,fun h => (je h).mono ji,ii,?_,?_⟩
  · intro y hy ny
    by_contra! none
    have iii : G.IsIndepSet (insert y I : Finset V) := by
      intro x hx z hz ne
      rcases mem_insert.mp hx with hxy|hxi <;> rcases mem_insert.mp hz with hzy|hzi
      · exact (ne (hxy.trans hzy.symm)).elim
      · subst x; exact none _ hzi
      · subst z; exact fun h => none _ hxi h.symm
      · exact ii hxi hzi ne
    have ins : insert y I ∈ R :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy ia),ji.trans (subset_insert _ _),iii⟩
    have t := top _ ins
    rw [card_insert_of_notMem ny] at t
    omega
  · exact (Nat.add_le_add_left (slow_color_aux_mono G _ u _ _
      (sdiff_subset_sdiff Subset.rfl ji) le_rfl hu) _).trans price
