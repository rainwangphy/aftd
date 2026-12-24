import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeMassStop

/-!
# cake_mass_split_game

Topic: fair_division   Node: d5c82f28ef28

Provenance: original. Related work: Original follow-up to cake_finite_query_game_criterion (OP-4191). Compare strict mediation in https://www.ijcai.org/Proceedings/15/Papers/074.pdf, Definition 1 and Lemma 2, and the RW+ model in https://arxiv.org/pdf/1705.02946, §8.

For implicit natural n the arguments in order are a real ε, a cap C in WithTop ℕ allowing infinity, a natural budget, and a list s of columns of type Fin n → ℝ. At zero budget a list s of mass columns must satisfy cake_mass_stop ε C s. At positive budget the player can stop under that condition or decompose s as a prefix L, one column u and a suffix R. Pick a row i and a real x in [0,u i]. For every vector v satisfying v i = x and 0 ≤ v j ≤ u j for all j, the player must win at one less budget on L followed by v, u−v and R.
-/

def cake_mass_split_game {n : ℕ} (ε : ℝ) (C : WithTop ℕ) :
    ℕ → List (Fin n → ℝ) → Prop := Nat.rec (cake_mass_stop ε C) fun _ win s =>
    cake_mass_stop ε C s ∨
    ∃ (L : List (Fin n → ℝ)) (u : Fin n → ℝ) (R : List (Fin n → ℝ)),
      s = L ++ (u :: R) ∧ ∃ (i : Fin n) (x : ℝ), 0 ≤ x ∧ x ≤ u i ∧
        ∀ v : Fin n → ℝ, v i = x → (∀ j, 0 ≤ v j ∧ v j ≤ u j) →
          win (L ++ (v :: (u - v) :: R))
