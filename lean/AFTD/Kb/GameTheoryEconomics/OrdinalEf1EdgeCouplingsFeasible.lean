import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileEdge
import AFTD.Kb.GameTheoryEconomics.AllocationDist

/-!
# ordinal_ef1_edge_couplings_feasible

Topic: fair_division   Node: 2820c645dcfc

Provenance: helper lemma. For OP-4471 following OP-4259. Allocation distance is from arXiv:2612.18859 §2. The two-ranking restrictions and budget tradeoff are proposed here.

At fixed natural budgets K and h and real bound r, a rule μ assigns valid profile lotteries everywhere and for each (K,h) edge admits a nonnegative coupling matrix with the prescribed endpoint laws as its row and column sums and expected allocation distance at most r. Couplings may differ across edges.
-/

def ordinal_ef1_edge_couplings_feasible {m : ℕ} (K h : ℕ) (r : ℝ)
    (μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ) : Prop :=
  (∀ π σ, ordinal_ef1_profile_lottery π σ (μ π σ)) ∧
  ∀ π σ ρ τ, ordinal_ef1_profile_edge K h π σ ρ τ →
    ∃ γ : (Fin m → Fin 2) → (Fin m → Fin 2) → ℝ,
      (∀ a b, 0 ≤ γ a b) ∧ (∀ a, ∑ b, γ a b = μ π σ a) ∧
      (∀ b, ∑ a, γ a b = μ ρ τ b) ∧
      (∑ a, ∑ b, γ a b * (allocation_dist a b : ℝ)) ≤ r
