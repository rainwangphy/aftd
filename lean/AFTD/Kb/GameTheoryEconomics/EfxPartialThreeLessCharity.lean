import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityThreeLess
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion

/-!
# efx_partial_three_less_charity

Topic: fair_division   Node: a5345c6339e8

Provenance: original. Related work: OP-7, IN-3640. Compare arXiv:2102.10654 Theorem 4.1 for the general n−2 bound and Theorem 5.1 for four agents. The compressed tour and paired mixed offers handle arbitrary n and m.

For every natural number n at least four, every natural number m and any nonnegative real additive item values of the n agents on the m goods, some partial allocation of pairwise disjoint bundles satisfies EFX after removal of any single good including one valued at zero, every agent values her own bundle at least as much as the entire unallocated pool, and at most n−3 goods remain unallocated.
-/

open Finset EfxReach EfxPriorityPool

-- The counterexample statement for the unrestricted charity bound.
def not_efx_partial_three_less_charity : Prop :=
  ¬ (∀ (n m : ℕ), 4 ≤ n → ∀ (u : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ u i g) →
    ∃ X : Fin n → Finset (Fin m), is_partial_allocation X ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
        additive_valuation (u i) (X i)) ∧
      (∀ i, additive_valuation (u i) (EfxReach.spare X) ≤ additive_valuation (u i) (X i)) ∧
      (EfxReach.spare X).card ≤ n - 3)

theorem efx_partial_three_less_charity {n m : ℕ} (hn : 4 ≤ n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    ∃ X : Fin n → Finset (Fin m), is_partial_allocation X ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
        additive_valuation (u i) (X i)) ∧
      (∀ i, additive_valuation (u i) (EfxReach.spare X) ≤ additive_valuation (u i) (X i)) ∧
      (EfxReach.spare X).card ≤ n - 3 := by
  classical
  have hX (Y : Table n m) :
      IsClosed {r : ℝ | sufficient (fun i g => u i g + r) Y} := by
    unfold EfxPriorityPool.sufficient
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_const) (IsClosed.inter ?_ (IsClosed.inter ?_ isClosed_const))
    refine isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
      (fun ne => isClosed_iInter (fun g => isClosed_iInter (fun hg => ?_)))))
    dsimp [additive_valuation]
    apply isClosed_le <;> fun_prop
    refine isClosed_iInter (fun i => ?_)
    dsimp [additive_valuation]
    apply isClosed_le <;> fun_prop
  have hC : IsClosed {r : ℝ | ∃ Y : Table n m, sufficient (fun i g => u i g + r) Y} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite hX
  have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
    rw [closure_Ioi];exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have h : Set.Ioi (0 : ℝ) ⊆ {r : ℝ | ∃ Y : Table n m, sufficient (fun i g => u i g + r) Y} :=
    fun r hr => by
      obtain ⟨Y,ok,_⟩ := efx_priority_three_less (u:=fun i g => u i g + r) ⟨0,by omega⟩ hn
        (fun i g => add_pos_of_nonneg_of_pos (hu i g) hr)
      exact ⟨Y,ok⟩
  have hh := (closure_minimal h hC) hz
  change ∃ Y, sufficient (fun i g => u i g + 0) Y at hh
  simpa only [add_zero,EfxPriorityPool.sufficient] using hh
