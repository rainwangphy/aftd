import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph

/-!
# lazebnik_ustimenko_lambda_graph_adj_inl_inr

Topic: graphs   Node: 08aa6eef3677

Provenance: helper lemma. Sanity lemma for the definition lazebnik_ustimenko_lambda_graph (OP-3475).

Sanity check of the definition: in Lambda_{k,F} a left vertex l is adjacent to a right vertex r iff for every index i with 2 ≤ i ≤ k, l_i + r_i equals r_0 l_{i-2} when i ≡ 2, 3 (mod 4) and l_0 r_{i-2} when i ≡ 0, 1 (mod 4).
-/

theorem lazebnik_ustimenko_lambda_graph_adj_inl_inr (F : Type*) [Field F] (k : ℕ) (l : {l : Fin (k + 1) → F // l 1 = l 2}) (r : {r : Fin (k + 1) → F // r 1 = 0}) : (lazebnik_ustimenko_lambda_graph F k).Adj (Sum.inl l) (Sum.inr r) ↔ ∀ i : Fin (k + 1), 2 ≤ i.val → l.1 i + r.1 i = if i.val % 4 = 2 ∨ i.val % 4 = 3 then r.1 0 * l.1 ⟨i.val - 2, by omega⟩ else l.1 0 * r.1 ⟨i.val - 2, by omega⟩ := by
  simp only [lazebnik_ustimenko_lambda_graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨l', r', h1, h2, h⟩ | ⟨l', r', h1, h2, h⟩⟩
    · cases h1; cases h2; exact h
    · cases h1
  · intro h
    exact ⟨by simp, Or.inl ⟨l, r, rfl, rfl, h⟩⟩
