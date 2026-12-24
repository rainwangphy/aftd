import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.CakePieceValue

/-!
# cake_budget_guarantee

Topic: fair_division   Node: 80df0fbe8300

Provenance: original. Related work: Original follow-up to cake_finite_query_game_criterion (OP-4191). Compare strict mediation in https://www.ijcai.org/Proceedings/15/Papers/074.pdf, Definition 1 and Lemma 2, and the RW+ model in https://arxiv.org/pdf/1705.02946, §8.

For n agents, error ε, cap C in WithTop ℕ, Boolean safe and measures μ, cake_budget_guarantee ε C safe μ p P requires every legal run of the deterministic protocol p on μ to satisfy P(q,b), where q counts all queries and b counts Cut queries, including failures. Each reached leaf must have marks from 0 to 1 in nondecreasing order, at most C cells for each agent (including zero-width cells), and for every i,j the value to i of j's share at most the value to i of i's share plus ε. Follow Eval at the true real closed-interval value. At Cut(i,x,a) follow every point y with x ≤ y ≤ 1 of real closed-interval value μ_i([x,y]) = a, and follow none exactly when there is no such point. If safe is true, additionally every reached Cut must have x ≥ 0 and at least one such point. There is no separate feasibility requirement on Eval.
-/

def cake_budget_guarantee {n : ℕ} (ε : ℝ) (C : WithTop ℕ) (safe : Bool)
    (μ : Fin n → MeasureTheory.Measure ℝ) :
    RwCakeProtocol n → (ℕ → ℕ → Prop) → Prop
  | .leaf k t o, P => P 0 0 ∧ t 0 = 0 ∧ t k = 1 ∧ (∀ j < k, t j ≤ t (j+1)) ∧
      (∀ i, ((Finset.univ.filter fun l => o l = i).card : WithTop ℕ) ≤ C) ∧
      ∀ i j, cake_piece_value μ k t o i j ≤ cake_piece_value μ k t o i i + ε
  | .eval i x y next, P =>
      cake_budget_guarantee ε C safe μ (next ((μ i).real (Set.Icc x y))) (fun q b => P (q+1) b)
  | .cut i x a next, P =>
      (safe = true → 0 ≤ x ∧ ∃ y, x ≤ y ∧ y ≤ 1 ∧ (μ i).real (Set.Icc x y) = a) ∧
      (∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) = a →
        cake_budget_guarantee ε C safe μ (next (some y)) (fun q b => P (q+1) (b+1))) ∧
      ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ a) →
        cake_budget_guarantee ε C safe μ (next none) (fun q b => P (q+1) (b+1)))
