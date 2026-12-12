import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniversallyTruthfulSosCScAlphaApproximation
import AFTD.Kb.GameTheoryEconomics.UniversallyTruthfulMechanism
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsWelfareAlphaApproximation
import AFTD.Kb.GameTheoryEconomics.IsCSingleCrossing
import AFTD.Kb.GameTheoryEconomics.IsSubmodularOverSignals
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.UniversallyTruthfulExpectedAlloc

/-!
# not_op_2827_strictly_smaller_sampling_bound_conjecture

Topic: mechanism_design   Node: d651d5dace16

Provenance: original. Related work: refutes `op_2827_strictly_smaller_sampling_bound_conjecture`

The statement `op_2827_strictly_smaller_sampling_bound_conjecture` is false: The statement asserts that for any c ∈ (1, 1 + √2), there exists α < 4c^2/(c+1)^2 such that for every 3-bidder setting with finite linearly ordered signal spaces, there exists a universally truthful mechanism M achieving an α-approximation for all valid valuations.
For c = 2, the bound 4c^2/(c+1)^2 equals 16/9 < 2.
When signal spaces are singletons (S i = PUnit), any mechanism's expected allocation rule is a constant probability distribution (q₁, q₂, q₃) with q₁ + q₂ + q₃ ≤ 1.
For each bidder k ∈ {1, 2, 3}, the valuation v_k where bidder k has value 1 and others 0 satisfies nonnegativity, monotonicity, SOS, and c-single crossing. To approximate social welfare within α on profile v_k, the mechanism must allocate to k with probability q_k ≥ 1/α.
Summing over all three bidders gives 1 ≥ q₁ + q₂ + q₃ ≥ 3/α, which forces α ≥ 3.
Since 3 ≤ α < 16/9 is impossible, the statement is false.
-/

theorem not_op_2827_strictly_smaller_sampling_bound_conjecture : ¬ (∀ (c : ℝ) (hc1 : 1 < c) (hc2 : c < 1 + Real.sqrt 2), ∃ (α : ℝ), α < 4 * c^2 / (c + 1)^2 ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι = 3)
        (S : ι → Type*) [∀ i, Fintype (S i)] [∀ i, LinearOrder (S i)],
        ∃ (M : UniversallyTruthfulMechanism ι S),
          is_universally_truthful_sos_c_sc_alpha_approximation M c α) := by
  intro h
  have hc1 : (1:ℝ) < 2 := by norm_num
  have hc2 : (2:ℝ) < 1 + Real.sqrt 2 := by
    have : (1:ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  rcases h 2 hc1 hc2 with ⟨α, hα_lt, hM_all⟩
  have hn : Fintype.card (ULift.{_, 0} (Fin 3)) = 3 := by simp [Fintype.card_ulift]
  have h_inst := @hM_all (ULift.{_, 0} (Fin 3)) _ _ hn (fun _ => ULift.{_, 0} PUnit) _ _
  rcases h_inst with ⟨M, hM⟩
  have h_bound : 4 * (2:ℝ)^2 / ((2:ℝ) + 1)^2 = 16 / 9 := by norm_num
  rw [h_bound] at hα_lt
  dsimp [is_universally_truthful_sos_c_sc_alpha_approximation] at hM
  let v_test (k : ULift.{_, 0} (Fin 3)) (i : ULift.{_, 0} (Fin 3)) (_s : ULift.{_, 0} (Fin 3) → ULift.{_, 0} PUnit) : ℝ :=
    if i = k then 1 else 0
  have v_test_nonneg (k : ULift.{_, 0} (Fin 3)) : ∀ i s, 0 ≤ v_test k i s := by
    intro i s; dsimp [v_test]; split_ifs <;> norm_num
  have v_test_mono (k : ULift.{_, 0} (Fin 3)) : ∀ i, Monotone (v_test k i) := by
    intro i s1 s2 _
    have : s1 = s2 := Subsingleton.elim s1 s2
    subst this; exact le_rfl
  have v_test_sos (k : ULift.{_, 0} (Fin 3)) : IsSubmodularOverSignals (fun _ => ULift.{_, 0} PUnit) (v_test k) := by
    intro j i u z ai bi _ _
    have : ai = bi := Subsingleton.elim ai bi
    subst this; simp
  have v_test_sc (k : ULift.{_, 0} (Fin 3)) : IsCSingleCrossing (fun _ => ULift.{_, 0} PUnit) 2 (v_test k) := by
    intro i j s ai bi _
    have : ai = bi := Subsingleton.elim ai bi
    subst this; simp
  have h_welfare : ∀ k : ULift.{_, 0} (Fin 3), 1 ≤ α * universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := by
    intro k
    have h_app := hM (v_test k) (v_test_nonneg k) (v_test_mono k) (v_test_sos k) (v_test_sc k)
    dsimp [is_welfare_alpha_approximation] at h_app
    specialize h_app (fun _ => ULift.up PUnit.unit) k
    have h_vk : v_test k k (fun _ => ULift.up PUnit.unit) = 1 := by
      dsimp [v_test]; simp
    rw [h_vk] at h_app
    have h_sum_k : (∑ j : ULift.{_, 0} (Fin 3), universally_truthful_expected_alloc M j (fun _ => ULift.up PUnit.unit) * v_test k j (fun _ => ULift.up PUnit.unit)) =
        universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := by
      rw [Finset.sum_eq_single k]
      · dsimp [v_test]; simp
      · intro b _ hbk
        dsimp [v_test]
        have : (if b = k then (1:ℝ) else 0) = 0 := by simp [hbk]
        rw [this, mul_zero]
      · intro hk; exfalso; exact hk (Finset.mem_univ k)
    rw [h_sum_k] at h_app
    exact h_app
  have h_sum_le : (∑ k : ULift.{_, 0} (Fin 3), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit)) ≤ 1 := by
    let _ : Fintype M.State := M.fintypeState
    dsimp [universally_truthful_expected_alloc]
    rw [Finset.sum_comm]
    have h1 : ∀ m : M.State, (∑ k : ULift.{_, 0} (Fin 3), M.prob m * if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then 1 else 0) ≤ M.prob m := by
      intro m
      rw [← Finset.mul_sum]
      have h_le : (∑ k : ULift.{_, 0} (Fin 3), if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then (1:ℝ) else 0) ≤ 1 := by
        cases M.alloc m (fun _ => ULift.up PUnit.unit) with
        | none =>
          have h_zero : (∑ k : ULift.{_, 0} (Fin 3), if (none : Option (ULift.{_, 0} (Fin 3))) = some k then (1:ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            simp
          rw [h_zero]
          norm_num
        | some a =>
          have h_sum : (∑ k : ULift.{_, 0} (Fin 3), if some a = some k then (1:ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba
              simp [hba.symm]
            · intro ha; exfalso; exact ha (Finset.mem_univ a)
          rw [h_sum]
      have hp := M.prob_nonneg m
      have : M.prob m * (∑ k : ULift.{_, 0} (Fin 3), if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then (1:ℝ) else 0) ≤ M.prob m * 1 :=
        mul_le_mul_of_nonneg_left h_le hp
      linarith
    have h2 : (∑ m : M.State, ∑ k : ULift.{_, 0} (Fin 3), M.prob m * if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then 1 else 0) ≤ ∑ m : M.State, M.prob m :=
      Finset.sum_le_sum (fun m _ => h1 m)
    have h3 : ∑ m : M.State, M.prob m = 1 := M.prob_sum
    linarith
  have h_sum_ge : (3:ℝ) ≤ α * ∑ k : ULift.{_, 0} (Fin 3), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := by
    have h_card : (∑ _k : ULift.{_, 0} (Fin 3), (1:ℝ)) = 3 := by
      simp [Fintype.card_ulift]
    rw [← h_card, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => h_welfare k)
  have h_alloc_nonneg : 0 ≤ ∑ k : ULift.{_, 0} (Fin 3), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := by
    apply Finset.sum_nonneg
    intro k _
    dsimp [universally_truthful_expected_alloc]
    apply Finset.sum_nonneg
    intro m _
    have hp := M.prob_nonneg m
    split_ifs <;> linarith
  have hα_pos : 0 < α := by
    by_contra h_not
    have h_le : α ≤ 0 := not_lt.mp h_not
    have h_contra : (3:ℝ) ≤ 0 := by
      calc (3:ℝ) ≤ α * ∑ k : ULift.{_, 0} (Fin 3), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := h_sum_ge
      _ ≤ 0 * ∑ k : ULift.{_, 0} (Fin 3), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := mul_le_mul_of_nonneg_right h_le h_alloc_nonneg
      _ = 0 := by ring
    linarith
  have h_le_α : α * (∑ k : ULift.{_, 0} (Fin 3), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit)) ≤ α * 1 :=
    mul_le_mul_of_nonneg_left h_sum_le (le_of_lt hα_pos)
  linarith
