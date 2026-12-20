import AFTD.Prelude

/-!
# six_flow_zero_mean_column

Topic: graphs   Node: 08e6d4c22dc4

Provenance: helper lemma. OP-3587, signed cube obstruction direction

One edge column in a nonempty family of congruent six-flows. Its integer entries have magnitude one through five, are congruent modulo six, and sum to zero.
-/

def six_flow_zero_mean_column {m : ℕ} (hm : 0 < m) (f : Fin m → ℤ) : Prop := (∀ i, 1 ≤ |f i| ∧ |f i| ≤ 5) ∧ (∀ i, 6 ∣ f i - f ⟨0,hm⟩) ∧ ∑ i, f i = 0
