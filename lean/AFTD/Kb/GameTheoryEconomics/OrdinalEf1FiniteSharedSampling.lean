import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileEdge
import AFTD.Kb.GameTheoryEconomics.AllocationDist

/-!
# ordinal_ef1_finite_shared_sampling

Topic: fair_division   Node: 560c35234d74

Provenance: helper lemma. For OP-4471 following OP-4259. Allocation distance is from arXiv:2612.18859 §2. The two-ranking restrictions and budget tradeoff are proposed here.

For a bound function b and a rule μ on pairs of rankings, require valid profile lotteries everywhere and a single probability vector on finitely many seeds. One deterministic draw function of the profile and seed must realize μ at each profile. For all natural K and all positive h, every (K,h) edge has expected allocation distance at most b K h when both endpoints use the same seed.
-/

def ordinal_ef1_finite_shared_sampling {m : ℕ} (b : ℕ → ℕ → ℝ)
    (μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ) : Prop :=
  (∀ π σ, ordinal_ef1_profile_lottery π σ (μ π σ)) ∧
  ∃ (n : ℕ) (w : Fin n → ℝ)
    (draw : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Fin n → Fin m → Fin 2),
    w ∈ stdSimplex ℝ (Fin n) ∧
    (∀ π σ a, (∑ s, if draw π σ s = a then w s else 0) = μ π σ a) ∧
    ∀ K h : ℕ, 1 ≤ h → ∀ π σ ρ τ, ordinal_ef1_profile_edge K h π σ ρ τ →
      (∑ s, w s * (allocation_dist (draw π σ s) (draw ρ τ s) : ℝ)) ≤ b K h
