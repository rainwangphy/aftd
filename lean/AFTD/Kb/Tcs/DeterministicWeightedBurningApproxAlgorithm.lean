import AFTD.Prelude
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# DeterministicWeightedBurningApproxAlgorithm

Topic: approximation   Node: 02c7a10f2a51

Provenance: original. Related work: arXiv:2612.02839 Sec. 4 and Sec. 5

A structure representing a deterministic polynomial-time approximation algorithm for vertex-weighted graph burning with approximation ratio c: it provides a function compute_schedule mapping a graph size n, a simple graph G on Fin n, and positive integer vertex weights w : Fin n → ℕ+ to a schedule (a list of vertices in Fin n) and a step count bounded by (n + 1)^C for some constant C : ℕ, such that whenever G is connected, the schedule is a valid burning schedule, and whenever G is connected and non-empty (0 < n), the length of the schedule is at most c times the vertex-weighted burning number of G with weights w.
-/

/-- A deterministic polynomial-time approximation algorithm for vertex-weighted graph burning with approximation ratio c. -/
structure DeterministicWeightedBurningApproxAlgorithm (c : ℝ) where
  compute_schedule : (n : ℕ) → SimpleGraph (Fin n) → (Fin n → ℕ+) → List (Fin n) × ℕ
  step_bound : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+),
    (compute_schedule n G w).2 ≤ (n + 1) ^ C
  is_valid : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : G.Connected) (w : Fin n → ℕ+) (v : Fin n),
    ∃ (i : Fin (compute_schedule n G w).1.length),
      directed_weighted_dist G w ((compute_schedule n G w).1.get i) v ≤
        (((compute_schedule n G w).1.length - 1 - i.val : ℕ) : ℕ∞)
  approx_ratio : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : G.Connected) (_ : 0 < n) (w : Fin n → ℕ+),
    ((compute_schedule n G w).1.length : ℝ) ≤ c * (vertex_weighted_burning_number G w : ℝ)
