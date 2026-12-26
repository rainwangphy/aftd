import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1FiniteSharedSampling
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1EdgeCouplingsFeasible
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileScale
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileSharedUpper
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1DiagonalTradeoff
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1DisagreementLower
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileCouplingsDiagonal
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule

/-!
# op_4471_simultaneous_recourse_tradeoff

Topic: fair_division   Node: d430fe2bc5bf

Provenance: original. Related work: For OP-4471 following OP-4259. Allocation distance is from arXiv:2612.18859 §2. The two-ranking restrictions and budget tradeoff are proposed here.

There exist real constants c and C, both positive, such that for every natural m at least 4 with Even m, both conclusions hold. For every natural L with 1 ≤ L ≤ m there exists a rule μ from two permutations of Fin m to real mass functions on allocations Fin m → Fin 2 satisfying ordinal_ef1_finite_shared_sampling (fun K h => C * ordinal_ef1_profile_scale m L K h) μ. For every such typed rule μ satisfying ordinal_ef1_profile_lottery π σ (μ π σ) for all π and σ, there exists a natural L with 1 ≤ L ≤ m such that for every natural K, every natural h ≥ 1 and every real r, ordinal_ef1_edge_couplings_feasible K h r μ implies c * ordinal_ef1_profile_scale m L K h ≤ r.
-/

/-- For every scale there is one common sampler for all budgets. Conversely each valid rule has one scale lower-bounding all its costs up to a constant even with separate edge couplings. -/
theorem op_4471_simultaneous_recourse_tradeoff :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 4 ≤ m → Even m →
      (∀ L : ℕ, 1 ≤ L → L ≤ m →
        ∃ μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ,
          ordinal_ef1_finite_shared_sampling
            (fun K h => C * ordinal_ef1_profile_scale m L K h) μ) ∧
      (∀ μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ,
        (∀ π σ, ordinal_ef1_profile_lottery π σ (μ π σ)) →
        ∃ L : ℕ, 1 ≤ L ∧ L ≤ m ∧ ∀ K h : ℕ, 1 ≤ h → ∀ r : ℝ,
          ordinal_ef1_edge_couplings_feasible K h r μ →
          c * ordinal_ef1_profile_scale m L K h ≤ r) := by
  refine ⟨1/2000,8,by norm_num,by norm_num,fun m hm he => ⟨?_,?_⟩⟩
  · exact fun L hl _ => ordinal_ef1_profile_shared_upper he hl
  intro μ _
  obtain ⟨L,lo,hi,D⟩ := ordinal_ef1_diagonal_tradeoff hm (fun π => μ π π)
  refine ⟨L,lo,hi,fun K h hh r u => ?_⟩
  let x := (m:ℝ)/L + (h:ℝ)*L
  have dx : min (m:ℝ) x ≤ 500*r := D h hh r (ordinal_ef1_profile_couplings_diagonal u)
  have mp : (4:ℝ) ≤ m := by exact_mod_cast hm
  have xp : 1 ≤ x := by
    have lh : 1 ≤ h*L := Nat.mul_pos hh lo
    have e : (1:ℝ) ≤ (h:ℝ)*L := by exact_mod_cast lh
    unfold x
    linarith [show (0:ℝ) ≤ m/(L:ℝ) by positivity]
  have floor : 1 ≤ min (m:ℝ) x := le_min (by linarith) xp
  have kp : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have dk : min (m:ℝ) (K:ℝ) ≤ 1500*r := by
    by_cases hk : 4 ≤ K
    · linarith [ordinal_ef1_disagreement_lower hm hk hh u]
    have small : (K:ℝ) ≤ 3 := by exact_mod_cast (show K ≤ 3 by omega)
    exact (min_le_right _ _).trans (by linarith)
  have sub : ordinal_ef1_profile_scale m L K h ≤ min (m:ℝ) (K:ℝ) + min (m:ℝ) x := by
    unfold ordinal_ef1_profile_scale
    rw [add_assoc]
    change min (m:ℝ) ((K:ℝ) + x) ≤ _
    rcases le_total (m:ℝ) (K:ℝ) with a | a
    · rw [min_eq_left a]
      exact (min_le_left _ _).trans (by linarith)
    rw [min_eq_right a]
    rcases le_total (m:ℝ) x with b | b
    · rw [min_eq_left b]
      exact (min_le_left _ _).trans (by linarith)
    rw [min_eq_right b]
    exact min_le_right _ _
  linarith only [dx,dk,sub]
