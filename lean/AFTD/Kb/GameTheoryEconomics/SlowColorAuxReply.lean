import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisLamAuxBddAbove
import AFTD.Kb.GameTheoryEconomics.LoomisLamBAuxBddAbove

/-!
# slow_color_aux_reply

Topic: combinatorial_games   Node: a8e549b0ca68

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

For any marked subset A of T and any sufficient horizon l, there is an independent reply I in A, nonempty when A is, with the score for A plus a sufficient-horizon residual cost bounded by the cost on T. An empty mark can leave the state unchanged.
-/

open Finset in
theorem slow_color_aux_reply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T A : Finset V) (hA : A ⊆ T) (l : ℕ) (hl : T.card ≤ l) :
    ∃ (I : Finset V) (u : ℕ) (hu : (T \ I).card ≤ u), I ⊆ A ∧ (A.Nonempty → I.Nonempty) ∧
      G.IsIndepSet (I : Set V) ∧
      A.card + sumColorCost.aux G u (T \ I) hu ≤ sumColorCost.aux G l T hl := by
  classical
  by_cases h : A = ∅
  · subst A
    refine ⟨∅,l,by simpa using hl,by simp,by simp,by simp [SimpleGraph.IsIndepSet],?_⟩
    simp
  have ht : T.Nonempty := (nonempty_iff_ne_empty.mpr h).mono hA
  cases l with
  | zero => have := card_pos.mpr ht; omega
  | succ l =>
    let a : {M : Finset V // M ⊆ T ∧ M.Nonempty} :=
      ⟨A,hA,nonempty_iff_ne_empty.mpr h⟩
    let Y := {I : Finset V // I ⊆ A ∧ I.Nonempty ∧ G.IsIndepSet (I : Set V)}
    have decr (I : Y) : (T \ I.val).card ≤ l := by
      have lt := card_lt_card (sdiff_ssubset (I.property.1.trans hA) I.property.2.1)
      omega
    let cost : Y → ℕ := fun I => sumColorCost.aux G l (T \ I.val) (decr I)
    have yi : Nonempty Y := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
      exact ⟨⟨{x},singleton_subset_iff.mpr hx, singleton_nonempty x, by simp [SimpleGraph.IsIndepSet]⟩⟩
    obtain ⟨I,hi⟩ := Nat.sInf_mem (Set.range_nonempty cost)
    refine ⟨I.val,l,decr I,I.property.1,fun _ => I.property.2.1,I.property.2.2,?_⟩
    change A.card + cost I ≤ _
    rw [hi,sumColorCost.aux.eq_2,if_neg ht.ne_empty]
    refine le_csSup (Set.finite_range _).bddAbove ?_
    exact ⟨a,rfl⟩
