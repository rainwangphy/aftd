import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG

/-!
# water_filling_f

Topic: approximation   Node: 47a74a6435af

Provenance: formalization of a published result. Source: arXiv:2611.30731, Section 2, p. 3

The water-filling lower bound function f(S) for a subset of jobs S ⊆ Fin n with processing times p on m machines is (1/2) * ∑_{j ∈ S} (p j)^2 + (1/2) * water_filling_g m (fun j => if j ∈ S then p j else 0).
-/

/-- The water-filling right-hand side f(S) = (1/2) p²(S) + (1/2) g(p_S). -/
noncomputable def water_filling_f (m : ℕ) {n : ℕ} (p : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := (1 / 2 : ℝ) * (∑ j ∈ S, (p j) ^ 2) +
  (1 / 2 : ℝ) * water_filling_g m (fun j => if j ∈ S then p j else 0)
