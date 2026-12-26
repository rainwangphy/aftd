import AFTD.Prelude

/-!
# is_normalized_matching_flow

Topic: combinatorics   Node: ec0e189315c2

Provenance: formalization of a published result. Source: arXiv:2612.40703 Section 1.3, equations (5)-(6)

A normalized matching flow on [t]^n consists of non-negative weights W_i(x) on directed edges (x, x+e_i) that vanish when x_i = t-1, with total outflow 1 from every non-top element and inflow N_n(rk(y)-1)/N_n(rk(y)) to every non-bottom element.
-/

/-- A normalized matching flow on the grid [t]^n = Fin n → Fin t. -/
def is_normalized_matching_flow (n t : ℕ) (W : Fin n → (Fin n → Fin t) → ℝ) : Prop :=
  (∀ i x, 0 ≤ W i x) ∧
  (∀ i x, (x i : ℕ) + 1 = t → W i x = 0) ∧
  (∀ x : Fin n → Fin t, (∃ i, (x i : ℕ) + 1 < t) → ∑ i : Fin n, W i x = 1) ∧
  (∀ y : Fin n → Fin t, (∃ i, 0 < (y i : ℕ)) →
    ∑ i ∈ Finset.univ.filter (fun i => 0 < (y i : ℕ)),
      W i (Function.update y i ⟨(y i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) (y i).isLt⟩) =
      (((Finset.univ : Finset (Fin n → Fin t)).filter (fun x => (∑ j : Fin n, (x j : ℕ)) = (∑ j : Fin n, (y j : ℕ)) - 1)).card : ℝ) /
      (((Finset.univ : Finset (Fin n → Fin t)).filter (fun x => (∑ j : Fin n, (x j : ℕ)) = (∑ j : Fin n, (y j : ℕ)))).card : ℝ))
