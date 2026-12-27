import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisLamAuxBddAbove
import AFTD.Kb.GameTheoryEconomics.LoomisLamBAuxBddAbove

/-!
# slow_color_aux_upper

Topic: combinatorial_games   Node: 026bc20f5243

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

With a nonempty state S and n+1 rounds available, at least the size of S, an optimal nonempty Lister mark exists. The value is at most its size plus the n-round residual value for every legal reply.
-/

open Finset in
theorem slow_color_aux_upper {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (n : ℕ) (hn : S.card ≤ n + 1) (hs : S.Nonempty) :
    ∃ M : Finset V, M ⊆ S ∧ M.Nonempty ∧
      ∀ I : Finset V, I ⊆ M → I.Nonempty → G.IsIndepSet (I : Set V) →
      ∀ hi : (S \ I).card ≤ n,
      sumColorCost.aux G (n+1) S hn ≤ M.card + sumColorCost.aux G n (S \ I) hi := by
  classical
  let A := {M : Finset V // M ⊆ S ∧ M.Nonempty}
  let B (M : A) := {I : Finset V // I ⊆ M.val ∧ I.Nonempty ∧ G.IsIndepSet (I : Set V)}
  have haux (M : A) (I : B M) : (S \ I.val).card ≤ n := by
    have lt := card_lt_card (sdiff_ssubset (I.property.1.trans M.property.1) I.property.2.1)
    omega
  let g (M : A) (I : B M) := sumColorCost.aux G n (S \ I.val) (haux M I)
  let f (M : A) := M.val.card + sInf (Set.range (g M))
  have a : Nonempty A := ⟨⟨S,Subset.rfl,hs⟩⟩
  obtain ⟨M,hM⟩ := Nat.sSup_mem (Set.range_nonempty f) (Set.finite_range _).bddAbove
  refine ⟨M.val,M.property.1,M.property.2,?_⟩
  intro I hI hi hind hcard
  rw [sumColorCost.aux.eq_2, if_neg hs.ne_empty]
  change sSup (Set.range f) ≤ _
  rw [← hM]
  exact Nat.add_le_add_left (Nat.sInf_le (show g M ⟨I,hI,hi,hind⟩ ∈ Set.range (g M) from
    ⟨⟨I,hI,hi,hind⟩,rfl⟩)) _
