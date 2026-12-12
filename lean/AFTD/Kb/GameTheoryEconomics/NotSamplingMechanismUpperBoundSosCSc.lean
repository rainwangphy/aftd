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
# not_sampling_mechanism_upper_bound_sos_c_sc

Topic: mechanism_design   Node: 9783f223df4a

Provenance: original. Related work: refutes `sampling_mechanism_upper_bound_sos_c_sc`

The statement `sampling_mechanism_upper_bound_sos_c_sc` is false: The statement asserts `∃ M, ∀ v, ...`, requiring a single mechanism M (whose allocation rulealloc takes only signals, not valuation functions) that achieves an α-approximation for all valid valuation profiles v simultaneously.

When signal spaces are trivial (S i = PUnit), any mechanism allocates with expected probabilities q_k satisfying ∑_{k ∈ ι} q_k ≤ 1. For each bidder k, the profile with v k = 1 and v j = 0 (j ≠ k) trivially satisfies nonnegativity, monotonicity, SOS, and c-single crossing (all differences are 0). Achieving an α-approximation requires 1 ≤ α * q_k for all k, whence |ι| ≤ α. For |ι| = 5 and c = 1, α = 1, yielding 5 ≤ 1, a contradiction.

In the paper (arXiv:2612.01633 Theorem 7.1), the valuation functions v_i are known to the auctioneer (interdependent values model), and the mechanism's proxy valuations and score profiles explicitly depend on v. Quantifying ∃ M before ∀ v without passing v to the mechanism makes the statement false for any |ι| > 4.
-/

theorem not_sampling_mechanism_upper_bound_sos_c_sc : ¬ (∀ (c : ℝ) (hc : 1 ≤ c) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Type*) [∀ i, Fintype (S i)] [∀ i, LinearOrder (S i)], ∃ (M : UniversallyTruthfulMechanism ι S),
      is_universally_truthful_sos_c_sc_alpha_approximation M c (4 * c^2 / (c + 1)^2)) := by
  intro h
  have hc : (1:ℝ) ≤ 1 := le_rfl
  have h_inst := @h 1 hc (ULift.{_, 0} (Fin 5)) _ _ (fun _ => ULift.{_, 0} PUnit) _ _
  rcases h_inst with ⟨M, hM⟩
  have h_alpha : 4 * (1:ℝ)^2 / ((1:ℝ) + 1)^2 = 1 := by norm_num
  rw [h_alpha] at hM
  dsimp [is_universally_truthful_sos_c_sc_alpha_approximation] at hM
  let v_test (k : ULift.{_, 0} (Fin 5)) (i : ULift.{_, 0} (Fin 5)) (_s : ULift.{_, 0} (Fin 5) → ULift.{_, 0} PUnit) : ℝ :=
    if i = k then 1 else 0
  have v_test_nonneg (k : ULift.{_, 0} (Fin 5)) : ∀ i s, 0 ≤ v_test k i s := by
    intro i s; dsimp [v_test]; split_ifs <;> norm_num
  have v_test_mono (k : ULift.{_, 0} (Fin 5)) : ∀ i, Monotone (v_test k i) := by
    intro i s1 s2 _
    have : s1 = s2 := Subsingleton.elim s1 s2
    subst this; exact le_rfl
  have v_test_sos (k : ULift.{_, 0} (Fin 5)) : IsSubmodularOverSignals (fun _ => ULift.{_, 0} PUnit) (v_test k) := by
    intro j i u z ai bi _ _
    have : ai = bi := Subsingleton.elim ai bi
    subst this; simp
  have v_test_sc (k : ULift.{_, 0} (Fin 5)) : IsCSingleCrossing (fun _ => ULift.{_, 0} PUnit) 1 (v_test k) := by
    intro i j s ai bi _
    have : ai = bi := Subsingleton.elim ai bi
    subst this; simp
  have h_welfare : ∀ k : ULift.{_, 0} (Fin 5), 1 ≤ universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := by
    intro k
    have h_app := hM (v_test k) (v_test_nonneg k) (v_test_mono k) (v_test_sos k) (v_test_sc k)
    dsimp [is_welfare_alpha_approximation] at h_app
    specialize h_app (fun _ => ULift.up PUnit.unit) k
    have h_vk : v_test k k (fun _ => ULift.up PUnit.unit) = 1 := by
      dsimp [v_test]; simp
    rw [h_vk] at h_app
    have h_sum_k : (∑ j : ULift.{_, 0} (Fin 5), universally_truthful_expected_alloc M j (fun _ => ULift.up PUnit.unit) * v_test k j (fun _ => ULift.up PUnit.unit)) =
        universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := by
      rw [Finset.sum_eq_single k]
      · dsimp [v_test]; simp
      · intro b _ hbk
        dsimp [v_test]
        have : (if b = k then (1:ℝ) else 0) = 0 := by simp [hbk]
        rw [this, mul_zero]
      · intro hk; exfalso; exact hk (Finset.mem_univ k)
    rw [h_sum_k] at h_app
    linarith
  have h_sum_ge : (5:ℝ) ≤ ∑ k : ULift.{_, 0} (Fin 5), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit) := by
    have h_card : (∑ _k : ULift.{_, 0} (Fin 5), (1:ℝ)) = 5 := by
      simp [Fintype.card_ulift]
    rw [← h_card]
    exact Finset.sum_le_sum (fun k _ => h_welfare k)
  have h_sum_le : (∑ k : ULift.{_, 0} (Fin 5), universally_truthful_expected_alloc M k (fun _ => ULift.up PUnit.unit)) ≤ 1 := by
    letI : Fintype M.State := M.fintypeState
    dsimp [universally_truthful_expected_alloc]
    rw [Finset.sum_comm]
    have h1 : ∀ m : M.State, (∑ k : ULift.{_, 0} (Fin 5), M.prob m * if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then 1 else 0) ≤ M.prob m := by
      intro m
      rw [← Finset.mul_sum]
      have h_le : (∑ k : ULift.{_, 0} (Fin 5), if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then (1:ℝ) else 0) ≤ 1 := by
        cases M.alloc m (fun _ => ULift.up PUnit.unit) with
        | none =>
          have h_zero : (∑ k : ULift.{_, 0} (Fin 5), if (none : Option (ULift.{_, 0} (Fin 5))) = some k then (1:ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            simp
          rw [h_zero]
          norm_num
        | some a =>
          have h_sum : (∑ k : ULift.{_, 0} (Fin 5), if some a = some k then (1:ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba
              simp [hba.symm]
            · intro ha; exfalso; exact ha (Finset.mem_univ a)
          rw [h_sum]
      have hp := M.prob_nonneg m
      have : M.prob m * (∑ k : ULift.{_, 0} (Fin 5), if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then (1:ℝ) else 0) ≤ M.prob m * 1 :=
        mul_le_mul_of_nonneg_left h_le hp
      linarith
    have h2 : (∑ m : M.State, ∑ k : ULift.{_, 0} (Fin 5), M.prob m * if M.alloc m (fun _ => ULift.up PUnit.unit) = some k then 1 else 0) ≤ ∑ m : M.State, M.prob m :=
      Finset.sum_le_sum (fun m _ => h1 m)
    have h3 : ∑ m : M.State, M.prob m = 1 := M.prob_sum
    linarith
  linarith
