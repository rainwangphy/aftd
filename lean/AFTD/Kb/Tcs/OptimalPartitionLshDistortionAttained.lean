import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSim
import AFTD.Kb.Tcs.PartitionLshDistortionBaselineFeasible
import AFTD.Kb.Tcs.IsPartitionCollisionMatrix
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected
import AFTD.Kb.Tcs.OptimalPartitionLshDistortion

/-!
# optimal_partition_lsh_distortion_attained

Topic: algorithms   Node: 53475758c723

Provenance: helper lemma. arXiv:2612.40672 Proposition 4

For every natural number n ≥ 1, the optimal partition LSH distortion optimal_partition_lsh_distortion n satisfies 1 ≤ optimal_partition_lsh_distortion n and is attained by a partition collision matrix P satisfying ulam_sim n π σ / optimal_partition_lsh_distortion n ≤ P π σ ≤ ulam_sim n π σ for all permutations π, σ.
-/

open scoped Classical BigOperators

noncomputable def optimal_partition_lsh_distortion_attained_P_of_w {n : ℕ} (w : Setoid (Equiv.Perm (Fin n)) → ℝ) (π σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ s : Setoid (Equiv.Perm (Fin n)), w s * (if s.r π σ then (1 : ℝ) else 0)

lemma optimal_partition_lsh_distortion_attained_continuous_eval_fst {n : ℕ} (s : Setoid (Equiv.Perm (Fin n))) :
    Continuous (fun p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ => p.1 s) :=
  (continuous_apply s).comp continuous_fst

lemma optimal_partition_lsh_distortion_attained_continuous_P_of_w {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    Continuous (fun p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ => optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ) := by
  unfold optimal_partition_lsh_distortion_attained_P_of_w
  refine continuous_finsetSum Finset.univ (fun s _ => ?_)
  exact (optimal_partition_lsh_distortion_attained_continuous_eval_fst s).mul continuous_const

lemma optimal_partition_lsh_distortion_attained_isClosed_setOf_forall {α β : Type*} [TopologicalSpace α] {p : β → α → Prop}
    (h : ∀ b, IsClosed {a | p b a}) : IsClosed {a | ∀ b, p b a} := by
  have : {a | ∀ b, p b a} = ⋂ b, {a | p b a} := by ext a; simp
  rw [this]
  exact isClosed_iInter h

lemma optimal_partition_lsh_distortion_attained_isClosed_feasible (n : ℕ) :
    IsClosed { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ |
      (∀ s, 0 ≤ p.1 s) ∧
      (∑ s, p.1 s = 1) ∧
      (1 ≤ p.2) ∧
      (p.2 ≤ (n : ℝ)) ∧
      (∀ π σ, ulam_sim n π σ ≤ p.2 * optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ) ∧
      (∀ π σ, optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ ≤ ulam_sim n π σ) } := by
  have h1 : IsClosed { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ | ∀ s, 0 ≤ p.1 s } :=
    optimal_partition_lsh_distortion_attained_isClosed_setOf_forall fun s =>
      isClosed_le continuous_const (optimal_partition_lsh_distortion_attained_continuous_eval_fst s)
  have h2 : IsClosed { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ | ∑ s, p.1 s = 1 } :=
    isClosed_eq (continuous_finsetSum Finset.univ (fun s _ => optimal_partition_lsh_distortion_attained_continuous_eval_fst s)) continuous_const
  have h3 : IsClosed { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ | 1 ≤ p.2 } :=
    isClosed_le continuous_const continuous_snd
  have h4 : IsClosed { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ | p.2 ≤ (n : ℝ) } :=
    isClosed_le continuous_snd continuous_const
  have h5 : IsClosed { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ | ∀ π σ, ulam_sim n π σ ≤ p.2 * optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ } :=
    optimal_partition_lsh_distortion_attained_isClosed_setOf_forall fun π =>
      optimal_partition_lsh_distortion_attained_isClosed_setOf_forall fun σ =>
        isClosed_le continuous_const (continuous_snd.mul (optimal_partition_lsh_distortion_attained_continuous_P_of_w π σ))
  have h6 : IsClosed { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ | ∀ π σ, optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ ≤ ulam_sim n π σ } :=
    optimal_partition_lsh_distortion_attained_isClosed_setOf_forall fun π =>
      optimal_partition_lsh_distortion_attained_isClosed_setOf_forall fun σ =>
        isClosed_le (optimal_partition_lsh_distortion_attained_continuous_P_of_w π σ) continuous_const
  have : { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ |
      (∀ s, 0 ≤ p.1 s) ∧
      (∑ s, p.1 s = 1) ∧
      (1 ≤ p.2) ∧
      (p.2 ≤ (n : ℝ)) ∧
      (∀ π σ, ulam_sim n π σ ≤ p.2 * optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ) ∧
      (∀ π σ, optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ ≤ ulam_sim n π σ) } =
      { p | ∀ s, 0 ≤ p.1 s } ∩ { p | ∑ s, p.1 s = 1 } ∩ { p | 1 ≤ p.2 } ∩ { p | p.2 ≤ (n : ℝ) } ∩
      { p | ∀ π σ, ulam_sim n π σ ≤ p.2 * optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ } ∩
      { p | ∀ π σ, optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ ≤ ulam_sim n π σ } := by
    ext p; simp [and_assoc]
  rw [this]
  exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

lemma optimal_partition_lsh_distortion_attained_isCompact_feasible (n : ℕ) :
    IsCompact { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ |
      (∀ s, 0 ≤ p.1 s) ∧
      (∑ s, p.1 s = 1) ∧
      (1 ≤ p.2) ∧
      (p.2 ≤ (n : ℝ)) ∧
      (∀ π σ, ulam_sim n π σ ≤ p.2 * optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ) ∧
      (∀ π σ, optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ ≤ ulam_sim n π σ) } := by
  have h_comp : IsCompact ((Set.univ.pi (fun (_ : Setoid (Equiv.Perm (Fin n))) => Set.Icc (0 : ℝ) 1)) ×ˢ Set.Icc (1 : ℝ) (n : ℝ)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  refine IsCompact.of_isClosed_subset h_comp (optimal_partition_lsh_distortion_attained_isClosed_feasible n) ?_
  intro p hp
  refine ⟨fun s _ => ⟨hp.1 s, ?_⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  have h_le : p.1 s ≤ ∑ s', p.1 s' := Finset.single_le_sum (fun s' _ => hp.1 s') (Finset.mem_univ s)
  rw [hp.2.1] at h_le
  exact h_le

lemma optimal_partition_lsh_distortion_attained_feasible_nonempty (n : ℕ) (hn : 1 ≤ n) :
    Set.Nonempty { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ |
      (∀ s, 0 ≤ p.1 s) ∧
      (∑ s, p.1 s = 1) ∧
      (1 ≤ p.2) ∧
      (p.2 ≤ (n : ℝ)) ∧
      (∀ π σ, ulam_sim n π σ ≤ p.2 * optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ) ∧
      (∀ π σ, optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ ≤ ulam_sim n π σ) } := by
  rcases partition_lsh_distortion_baseline_feasible n hn with ⟨P, ⟨w, hw_nonneg, hw_sum, hw_P⟩, hP_sim⟩
  refine ⟨(w, (n : ℝ)), hw_nonneg, hw_sum, ?_, le_rfl, ?_, ?_⟩
  · dsimp; exact_mod_cast hn
  · intro π σ
    have h1 := (hP_sim π σ).1
    have hw_P_eq : optimal_partition_lsh_distortion_attained_P_of_w w π σ = P π σ := by
      unfold optimal_partition_lsh_distortion_attained_P_of_w
      exact (hw_P π σ).symm
    dsimp
    rw [hw_P_eq]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rwa [div_le_iff₀ hn_pos, mul_comm] at h1
  · intro π σ
    have h2 := (hP_sim π σ).2
    have hw_P_eq : optimal_partition_lsh_distortion_attained_P_of_w w π σ = P π σ := by
      unfold optimal_partition_lsh_distortion_attained_P_of_w
      exact (hw_P π σ).symm
    dsimp
    rw [hw_P_eq]
    exact h2

/-- The optimal partition LSH distortion for normalized Ulam similarity is attained for every n ≥ 1. -/
theorem optimal_partition_lsh_distortion_attained (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ optimal_partition_lsh_distortion n ∧
    ∃ P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ,
      is_partition_collision_matrix n P ∧
      ∀ π σ, ulam_sim n π σ / optimal_partition_lsh_distortion n ≤ P π σ ∧
             P π σ ≤ ulam_sim n π σ := by
  have h_comp := optimal_partition_lsh_distortion_attained_isCompact_feasible n
  have h_ne := optimal_partition_lsh_distortion_attained_feasible_nonempty n hn
  obtain ⟨p_opt, hp_opt, h_min⟩ := h_comp.exists_isMinOn h_ne continuous_snd.continuousOn
  let D_star := p_opt.2
  let P_star := optimal_partition_lsh_distortion_attained_P_of_w p_opt.1
  have h_pos : 0 < D_star := by linarith [hp_opt.2.2.1]
  have hP_star_mat : is_partition_collision_matrix n P_star :=
    ⟨p_opt.1, hp_opt.1, hp_opt.2.1, fun π σ => rfl⟩
  have hP_star_bounds : ∀ π σ, ulam_sim n π σ / D_star ≤ P_star π σ ∧ P_star π σ ≤ ulam_sim n π σ := by
    intro π σ
    refine ⟨?_, hp_opt.2.2.2.2.2 π σ⟩
    have h := hp_opt.2.2.2.2.1 π σ
    rwa [div_le_iff₀ h_pos, mul_comm]
  have h_opt_eq : optimal_partition_lsh_distortion n = D_star := by
    unfold optimal_partition_lsh_distortion
    apply le_antisymm
    · apply csInf_le
      · refine ⟨1, ?_⟩
        rintro d ⟨hd, -⟩
        exact hd
      · exact ⟨hp_opt.2.2.1, P_star, hP_star_mat, hP_star_bounds⟩
    · apply le_csInf
      · exact ⟨D_star, hp_opt.2.2.1, P_star, hP_star_mat, hP_star_bounds⟩
      · rintro D ⟨h1D, P, ⟨w, hw_nonneg, hw_sum, hw_P⟩, hP_bounds⟩
        by_cases hDn : D ≤ (n : ℝ)
        · have hp : (w, D) ∈ { p : (Setoid (Equiv.Perm (Fin n)) → ℝ) × ℝ |
              (∀ s, 0 ≤ p.1 s) ∧ (∑ s, p.1 s = 1) ∧ (1 ≤ p.2) ∧ (p.2 ≤ (n : ℝ)) ∧
              (∀ π σ, ulam_sim n π σ ≤ p.2 * optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ) ∧
              (∀ π σ, optimal_partition_lsh_distortion_attained_P_of_w p.1 π σ ≤ ulam_sim n π σ) } := by
            refine ⟨hw_nonneg, hw_sum, h1D, hDn, ?_, ?_⟩
            · intro π σ
              have := (hP_bounds π σ).1
              have hw_P_eq : optimal_partition_lsh_distortion_attained_P_of_w w π σ = P π σ := by
                unfold optimal_partition_lsh_distortion_attained_P_of_w
                exact (hw_P π σ).symm
              dsimp
              rw [hw_P_eq]
              have hD_pos : 0 < D := by linarith
              rwa [div_le_iff₀ hD_pos, mul_comm] at this
            · intro π σ
              have := (hP_bounds π σ).2
              have hw_P_eq : optimal_partition_lsh_distortion_attained_P_of_w w π σ = P π σ := by
                unfold optimal_partition_lsh_distortion_attained_P_of_w
                exact (hw_P π σ).symm
              dsimp
              rw [hw_P_eq]
              exact this
          exact h_min hp
        · have : D_star ≤ (n : ℝ) := hp_opt.2.2.2.1
          linarith
  rw [h_opt_eq]
  exact ⟨hp_opt.2.2.1, P_star, hP_star_mat, hP_star_bounds⟩
