import AFTD.Prelude
import AFTD.Kb.Tcs.QuadraticPartitionGadgetGapIdentity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C

/-!
# quadratic_partition_gadget_unbalanced_cost

Topic: combinatorics   Node: 343f7e4cf95e

Provenance: helper lemma. arXiv:2612.10978, Lemma 3.1

Let n, B : ℕ, and let e : Fin n → ℕ satisfy e i > 0 for all i and ∑ i, e i = 2 * B. For any permutation π : Equiv.Perm (Fin (n + 1)), define the rational quantities σ = ∑ i : Fin n, (e i : ℚ)^2, L = 2 * (B : ℚ) * σ + 1, W = L + 2 * (B : ℚ), processing times c = Fin.cases L (fun i => (e i : ℚ)), target start times t j = (W - c j) / 2, start times s j = ∑ k ∈ univ.filter (fun k => π k < π j), c k, cost R = ∑ j, (c j)^2 * (s j - t j)^2, and bound K = σ * (L / 2 + (B : ℚ))^2. If s 0 ≠ (B : ℚ), then K + L ≤ R.
-/

open Finset in
lemma quadratic_partition_gadget_unbalanced_cost_sq_sub_ge_one {M B : ℕ} (h : M ≠ B) :
    1 ≤ ((M : ℚ) - (B : ℚ)) ^ 2 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have : (M : ℚ) + 1 ≤ (B : ℚ) := by exact_mod_cast hlt
    have : 1 ≤ (B : ℚ) - (M : ℚ) := by linarith
    have : ((B : ℚ) - (M : ℚ)) ^ 2 = ((M : ℚ) - (B : ℚ)) ^ 2 := by ring
    nlinarith
  · have : (B : ℚ) + 1 ≤ (M : ℚ) := by exact_mod_cast hgt
    have : 1 ≤ (M : ℚ) - (B : ℚ) := by linarith
    nlinarith

open Finset in
lemma quadratic_partition_gadget_unbalanced_cost_one_le_L (n B : ℕ) (e : Fin n → ℕ) :
    let σ : ℚ := ∑ i : Fin n, ((e i : ℚ) ^ 2)
    let L : ℚ := 2 * (B : ℚ) * σ + 1
    1 ≤ L := by
  intro σ L
  have hσ : 0 ≤ σ := sum_nonneg (fun i _ => sq_nonneg _)
  have hB : 0 ≤ (B : ℚ) := Nat.cast_nonneg B
  dsimp [L]
  nlinarith

open Finset in
lemma quadratic_partition_gadget_unbalanced_cost_L_div_two_sub_B_nonneg (n B : ℕ) (e : Fin n → ℕ)
    (h_pos : ∀ i, 0 < e i) (h_sum : ∑ i, e i = 2 * B) :
    let σ : ℚ := ∑ i : Fin n, ((e i : ℚ) ^ 2)
    let L : ℚ := 2 * (B : ℚ) * σ + 1
    0 ≤ L / 2 - (B : ℚ) := by
  intro σ L
  by_cases hB : B = 0
  · subst hB
    dsimp [L]
    have hσ : 0 ≤ σ := by
      dsimp [σ]
      exact sum_nonneg (fun i _ => sq_nonneg _)
    linarith
  · have hn : 0 < n := by
      by_contra! h0
      have : n = 0 := Nat.le_zero.mp h0
      subst this
      have hz : ∑ i : Fin 0, e i = 0 := Fin.sum_univ_zero e
      omega
    have h_e0 : 1 ≤ (e ⟨0, hn⟩ : ℚ) := by
      have := h_pos ⟨0, hn⟩
      exact_mod_cast this
    have h_sq : 1 ≤ (e ⟨0, hn⟩ : ℚ) ^ 2 := by nlinarith
    have h_le : (e ⟨0, hn⟩ : ℚ) ^ 2 ≤ σ := by
      dsimp [σ]
      exact single_le_sum (fun i _ => sq_nonneg (e i : ℚ)) (mem_univ (⟨0, hn⟩ : Fin n))
    have hσ : 1 ≤ σ := le_trans h_sq h_le
    have hBq : 1 ≤ (B : ℚ) := by
      have : 1 ≤ B := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hB)
      exact_mod_cast this
    dsimp [L]
    nlinarith

open Finset in
lemma quadratic_partition_gadget_unbalanced_cost_c_nonneg (n B : ℕ) (e : Fin n → ℕ) :
    let σ : ℚ := ∑ i : Fin n, ((e i : ℚ) ^ 2)
    let L : ℚ := 2 * (B : ℚ) * σ + 1
    let c : Fin (n + 1) → ℚ := Fin.cases L (fun i => (e i : ℚ))
    ∀ k, 0 ≤ c k := by
  intro σ L c k
  refine Fin.cases ?_ ?_ k
  · dsimp [c, L]
    have hσ : 0 ≤ σ := sum_nonneg (fun i _ => sq_nonneg _)
    have hB : 0 ≤ (B : ℚ) := Nat.cast_nonneg B
    nlinarith
  · intro i
    dsimp [c]
    exact Nat.cast_nonneg (e i)

open Finset in
lemma quadratic_partition_gadget_unbalanced_cost_sum_c_erase_zero (n B : ℕ) (e : Fin n → ℕ) (h_sum : ∑ i, e i = 2 * B) :
    let L : ℚ := 2 * (B : ℚ) * (∑ i : Fin n, ((e i : ℚ) ^ 2)) + 1
    let c : Fin (n + 1) → ℚ := Fin.cases L (fun i => (e i : ℚ))
    ∑ k ∈ (univ : Finset (Fin (n + 1))).erase 0, c k = 2 * (B : ℚ) := by
  intro L c
  have h1 : ∑ k, c k = c 0 + ∑ i : Fin n, c i.succ := Fin.sum_univ_succ c
  have h2 : ∑ k, c k = c 0 + ∑ k ∈ (univ : Finset (Fin (n + 1))).erase 0, c k :=
    (add_sum_erase univ c (mem_univ 0)).symm
  have h3 : ∑ i : Fin n, c i.succ = 2 * (B : ℚ) := by
    change (∑ i : Fin n, (e i : ℚ)) = 2 * (B : ℚ)
    exact_mod_cast h_sum
  linarith

open Finset in
/-- Every unbalanced order in the quadratic Partition gadget has cost at least K + L. -/
theorem quadratic_partition_gadget_unbalanced_cost (n : ℕ) (e : Fin n → ℕ) (B : ℕ)
    (h_pos : ∀ i, 0 < e i) (h_sum : ∑ i, e i = 2 * B)
    (π : Equiv.Perm (Fin (n + 1))) :
    let σ : ℚ := ∑ i : Fin n, ((e i : ℚ) ^ 2)
    let L : ℚ := 2 * (B : ℚ) * σ + 1
    let W : ℚ := L + 2 * (B : ℚ)
    let c : Fin (n + 1) → ℚ := Fin.cases L (fun i => (e i : ℚ))
    let t : Fin (n + 1) → ℚ := fun j => (W - c j) / 2
    let s : Fin (n + 1) → ℚ :=
      fun j => ∑ k ∈ univ.filter (fun k => π k < π j), c k
    let R : ℚ := ∑ j : Fin (n + 1), (c j) ^ 2 * (s j - t j) ^ 2
    let K : ℚ := σ * (L / 2 + (B : ℚ)) ^ 2
    s 0 ≠ (B : ℚ) → K + L ≤ R := by
  intro σ L W c t s R K hs0
  have hc0 : c 0 = L := rfl
  have ht0 : t 0 = (B : ℚ) := by
    dsimp [t, W, c]
    ring
  let c_nat : Fin (n + 1) → ℕ := Fin.cases (2 * B * (∑ i, e i ^ 2) + 1) e
  have hc_nat : ∀ k, c k = (c_nat k : ℚ) := by
    refine Fin.cases ?_ ?_
    · dsimp [c, c_nat, L, σ]
      push_cast
      ring
    · intro i
      dsimp [c, c_nat]
  have hs0_nat : ∃ M : ℕ, s 0 = (M : ℚ) := by
    use ∑ k ∈ univ.filter (fun k => π k < π 0), c_nat k
    dsimp [s]
    push_cast
    exact sum_congr rfl (fun k _ => hc_nat k)
  obtain ⟨M, hM⟩ := hs0_nat
  have hM_ne_B : M ≠ B := by
    intro h
    subst h
    exact hs0 hM
  have hs0_diff_ge : 1 ≤ (s 0 - t 0) ^ 2 := by
    rw [ht0, hM]
    exact quadratic_partition_gadget_unbalanced_cost_sq_sub_ge_one hM_ne_B
  have hL1 : 1 ≤ L := quadratic_partition_gadget_unbalanced_cost_one_le_L n B e
  have h_term0 : L ^ 2 ≤ (c 0) ^ 2 * (s 0 - t 0) ^ 2 := by
    rw [hc0]
    nlinarith
  have hc_nonneg : ∀ k, 0 ≤ c k := quadratic_partition_gadget_unbalanced_cost_c_nonneg n B e
  have h_tot : ∑ k ∈ (univ : Finset (Fin (n + 1))).erase 0, c k = 2 * (B : ℚ) :=
    quadratic_partition_gadget_unbalanced_cost_sum_c_erase_zero n B e h_sum
  have h_L_sub_B_nonneg : 0 ≤ L / 2 - (B : ℚ) :=
    quadratic_partition_gadget_unbalanced_cost_L_div_two_sub_B_nonneg n B e h_pos h_sum
  have h_term_i : ∀ i : Fin n,
      (e i : ℚ) ^ 2 * (L / 2 - (B : ℚ)) ^ 2 ≤ (c i.succ) ^ 2 * (s i.succ - t i.succ) ^ 2 := by
    intro i
    let j := i.succ
    have hj0 : j ≠ 0 := Fin.succ_ne_zero i
    have h_ne : π 0 ≠ π j := fun h => hj0 (π.injective h).symm
    rcases lt_or_gt_of_ne h_ne with hj | hj
    · have hj_in : 0 ∈ univ.filter (fun k => π k < π j) := by
        rw [mem_filter]
        exact ⟨mem_univ 0, hj⟩
      have h_s_ge : L ≤ s j := by
        dsimp [s]
        have : c 0 ≤ ∑ k ∈ univ.filter (fun k => π k < π j), c k :=
          single_le_sum (fun k _ => hc_nonneg k) hj_in
        rwa [hc0] at this
      have h_diff_ge : L / 2 - (B : ℚ) ≤ s j - t j := by
        dsimp [t, W]
        linarith [hc_nonneg j]
      have h_sq_ge : (L / 2 - (B : ℚ)) ^ 2 ≤ (s j - t j) ^ 2 := by
        nlinarith
      have : c j = (e i : ℚ) := rfl
      rw [this]
      nlinarith
    · let S := univ.filter (fun k => π k < π j)
      have hj_not_in_S : j ∉ S := by
        rw [mem_filter]
        intro h
        exact lt_irrefl _ h.2
      have h_insert : (∑ k ∈ S, c k) + c j = ∑ k ∈ insert j S, c k := by
        rw [sum_insert hj_not_in_S, add_comm]
      have h_le_tot : ∑ k ∈ insert j S, c k ≤ ∑ k ∈ (univ : Finset (Fin (n + 1))).erase 0, c k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [mem_insert] at hk
          rcases hk with rfl | hk
          · rw [mem_erase]
            exact ⟨hj0, mem_univ _⟩
          · rw [mem_filter] at hk
            rw [mem_erase]
            refine ⟨?_, mem_univ k⟩
            rintro rfl
            have : π 0 < π 0 := lt_trans hk.2 hj
            exact lt_irrefl _ this
        · intro k _ _
          exact hc_nonneg k
      have h_s_le : s j + c j ≤ 2 * (B : ℚ) := by
        dsimp [s]
        rw [h_insert]
        linarith [h_le_tot, h_tot]
      have h_diff_ge : L / 2 - (B : ℚ) ≤ t j - s j := by
        dsimp [t, W]
        linarith [hc_nonneg j]
      have : (s j - t j) ^ 2 = (t j - s j) ^ 2 := by ring
      have h_sq_ge : (L / 2 - (B : ℚ)) ^ 2 ≤ (s j - t j) ^ 2 := by
        rw [this]
        nlinarith
      have : c j = (e i : ℚ) := rfl
      rw [this]
      nlinarith
  have h_sum_terms : σ * (L / 2 - (B : ℚ)) ^ 2 ≤ ∑ i : Fin n, (c i.succ) ^ 2 * (s i.succ - t i.succ) ^ 2 := by
    dsimp [σ]
    rw [sum_mul]
    exact sum_le_sum (fun i _ => h_term_i i)
  have h_split_R : R = (c 0) ^ 2 * (s 0 - t 0) ^ 2 + ∑ i : Fin n, (c i.succ) ^ 2 * (s i.succ - t i.succ) ^ 2 := by
    dsimp [R]
    exact Fin.sum_univ_succ _
  have h_R_ge : L ^ 2 + σ * (L / 2 - (B : ℚ)) ^ 2 ≤ R := by
    linarith [h_split_R, h_term0, h_sum_terms]
  have h_gap := quadratic_partition_gadget_gap_identity n e B
  dsimp [K, L, σ] at *
  linarith
