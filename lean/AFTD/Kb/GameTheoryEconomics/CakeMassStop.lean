import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_mass_stop

Topic: fair_division   Node: 8dfd617322f5

Provenance: original. Related work: Original follow-up to cake_finite_query_game_criterion (OP-4191). Compare strict mediation in https://www.ijcai.org/Proceedings/15/Papers/074.pdf, Definition 1 and Lemma 2, and the RW+ model in https://arxiv.org/pdf/1705.02946, §8.

For implicit natural n take ε in ℝ, C in WithTop ℕ (allowing an infinite cap), and s of type List (Fin n → ℝ), in that order. For a list s of columns of masses, one entry per agent, there exist a natural k, a monotone map g from the cell indices Fin s.length to Fin k and an owner map o from Fin k to Fin n. Each agent owns at most C of the k blocks. Empty blocks are allowed. For every i and j, the sum of row i over cells l with o(g(l))=j is at most the sum of row i over cells with o(g(l))=i plus ε.
-/

def cake_mass_stop {n : ℕ} (ε : ℝ) (C : WithTop ℕ) (s : List (Fin n → ℝ)) : Prop := ∃ (k : ℕ) (g : Fin s.length → Fin k) (o : Fin k → Fin n), Monotone g ∧
    (∀ i, ((Finset.univ.filter fun r => o r = i).card : WithTop ℕ) ≤ C) ∧
    ∀ i j, (∑ l : Fin s.length, if o (g l) = j then s.get l i else 0) ≤
      (∑ l : Fin s.length, if o (g l) = i then s.get l i else 0) + ε
