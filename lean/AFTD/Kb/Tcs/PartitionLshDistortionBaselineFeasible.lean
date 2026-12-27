import AFTD.Prelude
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.UlamSim
import AFTD.Kb.Tcs.IsPartitionCollisionMatrix
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# partition_lsh_distortion_baseline_feasible

Topic: algorithms   Node: b28b334e99b1

Provenance: helper lemma. arXiv:2612.40672 Section 1 and Proposition 4

For every natural number n ≥ 1, there exists a partition collision matrix P on Equiv.Perm (Fin n) satisfying ulam_sim n π σ / n ≤ P π σ ≤ ulam_sim n π σ for all permutations π, σ, showing that distortion D = n is feasible.
-/

open scoped BigOperators Classical

noncomputable def partition_lsh_distortion_baseline_feasible_w (n : ℕ) (s : Setoid (Equiv.Perm (Fin n))) : ℝ :=
  if s = ⊤ then 1 / (n : ℝ) else if s = ⊥ then 1 - 1 / (n : ℝ) else 0

noncomputable def partition_lsh_distortion_baseline_feasible_P (n : ℕ) (π σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ s : Setoid (Equiv.Perm (Fin n)), partition_lsh_distortion_baseline_feasible_w n s * if s π σ then 1 else 0

theorem partition_lsh_distortion_baseline_feasible_top_ne_bot (n : ℕ) (hn : 2 ≤ n) :
    (⊤ : Setoid (Equiv.Perm (Fin n))) ≠ ⊥ := by
  intro h
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro hc
    injection hc with hc
    omega
  let τ := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  have h_ne : τ ≠ 1 := by
    intro hc
    have : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by rw [hc]; rfl
    have : τ ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
    exact h0 (by omega)
  have h_rel : (⊤ : Setoid (Equiv.Perm (Fin n))).r τ 1 := trivial
  rw [h] at h_rel
  exact h_ne h_rel

theorem partition_lsh_distortion_baseline_feasible_w_nonneg (n : ℕ) (hn : 1 ≤ n) (s : Setoid (Equiv.Perm (Fin n))) :
    0 ≤ partition_lsh_distortion_baseline_feasible_w n s := by
  unfold partition_lsh_distortion_baseline_feasible_w
  split_ifs with h1 h2
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact_mod_cast hn
    linarith
  · rfl

theorem partition_lsh_distortion_baseline_feasible_w_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ s : Setoid (Equiv.Perm (Fin n)), partition_lsh_distortion_baseline_feasible_w n s = 1 := by
  by_cases h_top_bot : (⊤ : Setoid (Equiv.Perm (Fin n))) = ⊥
  · have hn1 : n = 1 := by
      by_contra hc
      have : 2 ≤ n := by omega
      exact partition_lsh_distortion_baseline_feasible_top_ne_bot n this h_top_bot
    have h_all : ∀ s : Setoid (Equiv.Perm (Fin n)), s = ⊤ := by
      intro s
      have : s ≤ ⊤ := le_top
      have : ⊥ ≤ s := bot_le
      rw [← h_top_bot] at this
      exact le_antisymm ‹s ≤ ⊤› ‹⊤ ≤ s›
    have h_sub : ({⊤} : Finset (Setoid (Equiv.Perm (Fin n)))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset h_sub]
    · simp only [Finset.sum_singleton, partition_lsh_distortion_baseline_feasible_w, ↓reduceIte]
      subst hn1
      simp
    · intro s _ hs
      simp only [Finset.mem_singleton] at hs
      exact (hs (h_all s)).elim
  · have h_sub : ({⊤, ⊥} : Finset (Setoid (Equiv.Perm (Fin n)))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset h_sub]
    · rw [Finset.sum_pair h_top_bot]
      have hbot_ne : (⊥ : Setoid (Equiv.Perm (Fin n))) ≠ ⊤ := Ne.symm h_top_bot
      simp only [partition_lsh_distortion_baseline_feasible_w, hbot_ne, ↓reduceIte]
      ring
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp only [partition_lsh_distortion_baseline_feasible_w, hs.1, hs.2, ↓reduceIte]

theorem partition_lsh_distortion_baseline_feasible_P_apply (n : ℕ) (hn : 1 ≤ n) (π σ : Equiv.Perm (Fin n)) :
    partition_lsh_distortion_baseline_feasible_P n π σ = if π = σ then 1 else 1 / (n : ℝ) := by
  unfold partition_lsh_distortion_baseline_feasible_P
  by_cases h_top_bot : (⊤ : Setoid (Equiv.Perm (Fin n))) = ⊥
  · have hn1 : n = 1 := by
      by_contra hc
      have : 2 ≤ n := by omega
      exact partition_lsh_distortion_baseline_feasible_top_ne_bot n this h_top_bot
    have h_all : ∀ s : Setoid (Equiv.Perm (Fin n)), s = ⊤ := by
      intro s
      have : s ≤ ⊤ := le_top
      have : ⊥ ≤ s := bot_le
      rw [← h_top_bot] at this
      exact le_antisymm ‹s ≤ ⊤› ‹⊤ ≤ s›
    have h_sub : ({⊤} : Finset (Setoid (Equiv.Perm (Fin n)))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset h_sub]
    · simp only [Finset.sum_singleton]
      have : (⊤ : Setoid (Equiv.Perm (Fin n))).r π σ := trivial
      simp only [partition_lsh_distortion_baseline_feasible_w, this, ↓reduceIte, mul_one]
      have : π = σ := by
        subst hn1
        exact Subsingleton.elim π σ
      simp only [this, ↓reduceIte]
      subst hn1
      simp
    · intro s _ hs
      simp only [Finset.mem_singleton] at hs
      exact (hs (h_all s)).elim
  · have h_sub : ({⊤, ⊥} : Finset (Setoid (Equiv.Perm (Fin n)))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset h_sub]
    · rw [Finset.sum_pair h_top_bot]
      have hbot_ne : (⊥ : Setoid (Equiv.Perm (Fin n))) ≠ ⊤ := Ne.symm h_top_bot
      simp only [partition_lsh_distortion_baseline_feasible_w, hbot_ne, ↓reduceIte]
      have htop_r : (⊤ : Setoid (Equiv.Perm (Fin n))).r π σ := trivial
      have hbot_r : (⊥ : Setoid (Equiv.Perm (Fin n))).r π σ ↔ π = σ := Iff.rfl
      simp only [htop_r, hbot_r, ↓reduceIte, mul_one]
      split_ifs with h_eq
      · ring
      · ring
    · intro s _ hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp only [partition_lsh_distortion_baseline_feasible_w, hs.1, hs.2, ↓reduceIte, zero_mul]

theorem partition_lsh_distortion_baseline_feasible_ulam_sim_le_one (n : ℕ) (hn : 1 ≤ n) (π σ : Equiv.Perm (Fin n)) :
    ulam_sim n π σ ≤ 1 := by
  unfold ulam_sim
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos, one_mul]
  have h_le : Finset.sup (Finset.filter (fun (A : Finset (Fin n)) =>
    ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ σ.symm x < σ.symm y)) Finset.univ) Finset.card ≤ n := by
    apply Finset.sup_le
    intro A hA
    have : A.card ≤ Fintype.card (Fin n) := Finset.card_le_univ A
    simp only [Fintype.card_fin] at this
    exact this
  exact_mod_cast h_le

theorem partition_lsh_distortion_baseline_feasible_one_div_le_ulam_sim (n : ℕ) (hn : 1 ≤ n) (π σ : Equiv.Perm (Fin n)) :
    1 / (n : ℝ) ≤ ulam_sim n π σ := by
  unfold ulam_sim
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff_of_pos_right hn_pos]
  have h_filt : ({⟨0, hn⟩} : Finset (Fin n)) ∈ Finset.filter (fun (A : Finset (Fin n)) =>
    ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ σ.symm x < σ.symm y)) Finset.univ := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst hx hy
    simp
  have h_le : ({⟨0, hn⟩} : Finset (Fin n)).card ≤
    Finset.sup (Finset.filter (fun (A : Finset (Fin n)) =>
      ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ σ.symm x < σ.symm y)) Finset.univ) Finset.card :=
    Finset.le_sup h_filt
  simp only [Finset.card_singleton] at h_le
  exact_mod_cast h_le

theorem partition_lsh_distortion_baseline_feasible_one_le_ulam_sim_self (n : ℕ) (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    1 ≤ ulam_sim n π π := by
  unfold ulam_sim
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos, one_mul]
  have h_filt : (Finset.univ : Finset (Fin n)) ∈ Finset.filter (fun (A : Finset (Fin n)) =>
    ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ π.symm x < π.symm y)) Finset.univ := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro x _ y _
    exact Iff.rfl
  have h_le := Finset.le_sup (f := Finset.card) h_filt
  rw [Finset.card_univ, Fintype.card_fin] at h_le
  exact_mod_cast h_le

/-- The constant-or-identity hash mixture satisfies the distortion constraints with D = n for every n ≥ 1. -/
theorem partition_lsh_distortion_baseline_feasible (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ,
      is_partition_collision_matrix n P ∧
      ∀ π σ, ulam_sim n π σ / (n : ℝ) ≤ P π σ ∧ P π σ ≤ ulam_sim n π σ := by
  refine ⟨partition_lsh_distortion_baseline_feasible_P n,
    ⟨partition_lsh_distortion_baseline_feasible_w n,
     partition_lsh_distortion_baseline_feasible_w_nonneg n hn,
     partition_lsh_distortion_baseline_feasible_w_sum n hn,
     fun π σ => rfl⟩, ?_⟩
  intro π σ
  rw [partition_lsh_distortion_baseline_feasible_P_apply n hn]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  split_ifs with h_eq
  · subst h_eq
    have h1 := partition_lsh_distortion_baseline_feasible_ulam_sim_le_one n hn π π
    have h2 := partition_lsh_distortion_baseline_feasible_one_le_ulam_sim_self n hn π
    constructor
    · have : ulam_sim n π π / (n : ℝ) ≤ 1 / (n : ℝ) := by
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have : (1 : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast hn
      linarith
    · exact h2
  · have h1 := partition_lsh_distortion_baseline_feasible_ulam_sim_le_one n hn π σ
    have h2 := partition_lsh_distortion_baseline_feasible_one_div_le_ulam_sim n hn π σ
    constructor
    · exact div_le_div_of_nonneg_right h1 (by positivity)
    · exact h2
