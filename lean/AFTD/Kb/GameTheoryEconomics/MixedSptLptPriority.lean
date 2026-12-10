import AFTD.Prelude

/-!
# mixed_spt_lpt_priority

Topic: equilibria   Node: af051f47513c

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:195

Given natural numbers n and m, a threshold h : ℕ, processing times p : Fin n → ℝ, machine index i : Fin m, and jobs k, j : Fin n, mixed_spt_lpt_priority h p i k j is the proposition that: if (i : ℕ) < h then p k < p j ∨ (p k = p j ∧ k < j) else p j < p k ∨ (p k = p j ∧ k < j).
-/

/-- Job priority on machine i: SPT on machines < h and LPT on machines ≥ h, with ties broken by smaller job index. -/
def mixed_spt_lpt_priority {n m : ℕ} (h : ℕ) (p : Fin n → ℝ) (i : Fin m) (k j : Fin n) : Prop := if (i : ℕ) < h then
    p k < p j ∨ (p k = p j ∧ k < j)
  else
    p j < p k ∨ (p k = p j ∧ k < j)
