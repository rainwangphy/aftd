import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph

/-!
# lazebnik_ustimenko_lambda_graph_not_adj_same_side

Topic: graphs   Node: 0ab9ac189033

Provenance: helper lemma. Sanity lemma for the definition lazebnik_ustimenko_lambda_graph (OP-3475).

Sanity check of the definition: Lambda_{k,F} is bipartite with the left and right vertices as its sides: no two left vertices are adjacent and no two right vertices are adjacent.
-/

theorem lazebnik_ustimenko_lambda_graph_not_adj_same_side (F : Type*) [Field F] (k : ℕ) : (∀ l l' : {l : Fin (k + 1) → F // l 1 = l 2}, ¬ (lazebnik_ustimenko_lambda_graph F k).Adj (Sum.inl l) (Sum.inl l')) ∧ (∀ r r' : {r : Fin (k + 1) → F // r 1 = 0}, ¬ (lazebnik_ustimenko_lambda_graph F k).Adj (Sum.inr r) (Sum.inr r')) := by
  simp only [lazebnik_ustimenko_lambda_graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro l l' ⟨-, ⟨a, b, h1, h2, -⟩ | ⟨a, b, h1, h2, -⟩⟩ <;> cases h2
  · rintro l l' ⟨-, ⟨a, b, h1, h2, -⟩ | ⟨a, b, h1, h2, -⟩⟩ <;> cases h1
