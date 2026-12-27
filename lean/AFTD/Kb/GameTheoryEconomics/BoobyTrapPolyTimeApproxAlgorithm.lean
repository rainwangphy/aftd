import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BoobyTrapGuarantee
import AFTD.Kb.GameTheoryEconomics.BoobyTrapMixedAttack
import AFTD.Kb.GameTheoryEconomics.BoobyTrapValue

/-!
# BoobyTrapPolyTimeApproxAlgorithm

Topic: combinatorial_games   Node: ef25e186ce8f

Provenance: formalization of a published result. Source: arXiv:2612.38048 Sec. 5.1 & Sec. 7

A structure parametrized by c : ℝ representing a polynomial-time approximation algorithm for the booby trap game. It contains a function compute_attack taking n : ℕ, a simple graph G on Fin n, and rational vertex weights w : Fin n → ℚ, returning a mixed attack in BoobyTrapMixedAttack G and a step count bounded by (n + 1)^C for some constant C : ℕ, such that whenever G is connected, n > 0, every w v ≥ 0, and ∑ v, w v > 0, the guarantee booby_trap_guarantee of the computed attack is at least c times booby_trap_value G (fun v => (w v : ℝ)).
-/

/-- A polynomial-time approximation algorithm for the one-trap booby trap game with approximation ratio c. -/
structure BoobyTrapPolyTimeApproxAlgorithm (c : ℝ) where
  compute_attack : (n : ℕ) → (G : SimpleGraph (Fin n)) → (Fin n → ℚ) → BoobyTrapMixedAttack G × ℕ
  step_bound : ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℚ),
    (compute_attack n G w).2 ≤ (n + 1) ^ C
  approx_ratio : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : G.Connected) (hn : 0 < n)
    (w : Fin n → ℚ) (_ : ∀ v, 0 ≤ w v) (_ : 0 < ∑ v, w v),
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    c * booby_trap_value G (fun v => (w v : ℝ)) ≤
      booby_trap_guarantee (fun v => (w v : ℝ)) (compute_attack n G w).1
