import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceLossFamily
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# not_mixed_manna_price_bounded_loss

Topic: fair_division   Node: c0c04593521c

Provenance: original. Related work: OP-13, arXiv:1807.10684. After the strict loss obstruction 84107, the weak floor test of 84200 and the nine-item scaling experiments 84332 and 84337.

For a profile of three real additive utility rows, use four complete assignments indexed by bits a,b. Item g goes to agent 0 if a=1 and otherwise to 2. A distinct c goes to agent 1 if b=1 and otherwise to 2. All other owners stay fixed. Each item goes to a maximizing agent at all four assignments and has weakly common signs across the three agents, all nonnegative or all nonpositive. Write i to j for strict envy by i toward j persisting after every single deletion from their two bundles. Require a failure 0 to 1 in 00, one toward 2 in 01, one from 2 in 10, and one of these three cases. In 11 there is a failure 1 to 0, or there are failures 1 to 2 in 11 and 2 to 0 in 10, or there are failures 2 to 0 in 11 and 1 to 2 in 01. The following assertion is false. There is a nonnegative real K such that for every number of items and every such profile and four assignments where agent 2 values g positively and c negatively, some complete EF1 Pareto-efficient assignment keeps agent 0 at least at its own 00 utility and the two other agents each lose at most K times the smaller absolute value of g and c for agent 2, relative to their own 00 utilities.
-/

theorem not_mixed_manna_price_bounded_loss :
    ¬ (∃ K : ℝ, 0 ≤ K ∧
      ∀ (m : ℕ) (u : Fin 3 → Fin m → ℝ) (g c : Fin m) (A : MannaWindow.Corners m),
        MannaCycle.same u → MannaWindow.cell u g c A → 0 < u 2 g → u 2 c < 0 →
        MannaWindow.pattern u A → ∃ B, MixedManna.fair u B ∧ MixedManna.efficient u B ∧
          MixedManna.value u (A false false) 0 0 ≤ MixedManna.value u B 0 0 ∧
          MixedManna.value u (A false false) 1 1 - MixedManna.value u B 1 1 ≤
            K * min (u 2 g) (-u 2 c) ∧
          MixedManna.value u (A false false) 2 2 - MixedManna.value u B 2 2 ≤
            K * min (u 2 g) (-u 2 c)) := by
  rintro ⟨K,hK,univ⟩
  obtain ⟨u,A,hv,cell,g,c,pat,_,bound⟩ :=
    mixed_manna_price_loss_family (2000+300*K) (by linarith)
  obtain ⟨B,f,p,x,b,h⟩ := univ 9 u 0 1 A hv cell (by linarith) (by linarith) pat
  rw [min_eq_right (by linarith : -u 2 1 ≤ u 2 0),c] at b h
  have t := bound B f p x (by linarith)
  linarith
