import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1FiniteSharedSampling
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1EdgeCouplingsFeasible
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileLottery
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileEdge

/-!
# ordinal_ef1_shared_sampling_implies_couplings

Topic: fair_division   Node: 2c42c4ad2c50

Provenance: helper lemma. For OP-4471 following OP-4259. Allocation distance is from arXiv:2612.18859 §2. The two-ranking restrictions and budget tradeoff are proposed here.

Any valid profile rule with a shared finite sampler achieving b has feasible separate couplings at cost b K h for every natural K and positive h.
-/

theorem ordinal_ef1_shared_sampling_implies_couplings {m : ℕ} {b : ℕ → ℕ → ℝ}
    {μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ}
    (hs : ordinal_ef1_finite_shared_sampling b μ) (K h : ℕ) (hh : 1 ≤ h) :
    ordinal_ef1_edge_couplings_feasible K h (b K h) μ := by
  obtain ⟨valid,n,w,f,hw,marg,cost⟩ := hs
  refine ⟨valid, ?_⟩
  intro π σ ρ τ he
  let X := f π σ
  let Y := f ρ τ
  let γ := fun a b => ∑ s, if X s = a ∧ Y s = b then w s else 0
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact Finset.sum_nonneg fun s _ => by split <;> [exact hw.1 s; exact le_rfl]
  · intro a
    unfold γ
    rw [Finset.sum_comm, ← marg π σ a]
    refine Finset.sum_congr rfl ?_
    intro s _
    by_cases e : f π σ s = a <;> simp [X, e]
  · intro b
    unfold γ
    rw [Finset.sum_comm, ← marg ρ τ b]
    refine Finset.sum_congr rfl ?_
    intro s _
    by_cases e : f ρ τ s = b <;> simp [Y, e]
  · refine le_trans (le_of_eq ?_) (cost K h hh π σ ρ τ he)
    unfold γ
    simp only [Finset.sum_mul]
    have swap (g : (Fin m → Fin 2) → Fin n → ℝ) :
        (∑ a, ∑ s, g a s) = ∑ s, ∑ a, g a s := Finset.sum_comm
    simp_rw [swap]
    simp [X, Y, ite_and, ite_mul, Finset.sum_ite_irrel]
