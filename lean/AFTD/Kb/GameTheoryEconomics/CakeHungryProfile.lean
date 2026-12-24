import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# cake_hungry_profile

Topic: fair_division   Node: 69a08f9f3787

Provenance: original. Related work: Original follow-up to cake_finite_query_game_criterion (OP-4191). Compare strict mediation in https://www.ijcai.org/Proceedings/15/Papers/074.pdf, Definition 1 and Lemma 2, and the RW+ model in https://arxiv.org/pdf/1705.02946, §8.

A hungry cake profile is an is_cake_profile μ for which each agent gives strictly positive real value to every closed interval [x,y] with 0 ≤ x < y ≤ 1.
-/

def cake_hungry_profile {n : ℕ} (μ : Fin n → MeasureTheory.Measure ℝ) : Prop := is_cake_profile μ ∧ ∀ i x y, 0 ≤ x → x < y → y ≤ 1 → 0 < (μ i).real (Set.Icc x y)
