import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# quadratic_partition_gadget_balanced_cost

Topic: combinatorics   Node: fc9da9a3053d

Provenance: helper lemma. arXiv:2612.10978, Lemma 3.1

Let n, B : ℕ, and let e : Fin n → ℕ satisfy e i > 0 for all i and ∑ i, e i = 2 * B. For any permutation π : Equiv.Perm (Fin (n + 1)), define the rational quantities σ = ∑ i : Fin n, (e i : ℚ)^2, L = 2 * (B : ℚ) * σ + 1, W = L + 2 * (B : ℚ), processing times c = Fin.cases L (fun i => (e i : ℚ)), target start times t j = (W - c j) / 2, start times s j = ∑ k ∈ univ.filter (fun k => π k < π j), c k, cost R = ∑ j, (c j)^2 * (s j - t j)^2, and bound K = σ * (L / 2 + (B : ℚ))^2. If s 0 = (B : ℚ), then R ≤ K.
-/

open Finset in
/-- Every balanced order in the quadratic Partition gadget has cost at most K. -/
theorem quadratic_partition_gadget_balanced_cost (n : ℕ) (e : Fin n → ℕ) (B : ℕ)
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
    s 0 = (B : ℚ) → R ≤ K := by
  intro sig L W c t s R K h_s0
  have hc0 : c 0 = L := Fin.cases_zero
  have hc_succ : ∀ i : Fin n, c i.succ = (e i : ℚ) := fun i => Fin.cases_succ i
  have hW : W = L + 2 * (B:ℚ) := rfl
  have hL : L = 2 * (B:ℚ) * sig + 1 := rfl
  have hsig_nonneg : 0 ≤ sig := by
    show 0 ≤ ∑ i : Fin n, ((e i : ℚ)^2)
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hL_pos : 0 < L := by
    rw [hL]
    have hB : (0:ℚ) ≤ (B:ℚ) := Nat.cast_nonneg B
    nlinarith [mul_nonneg hB hsig_nonneg]
  have hcsum_nat : ∑ i : Fin n, (e i : ℚ) = 2 * (B : ℚ) := by
    rw [← Nat.cast_sum, h_sum]
    push_cast
    ring
  have hcsum : ∑ j : Fin (n+1), c j = W := by
    rw [Fin.sum_univ_succ]
    have hstep : ∑ i : Fin n, c i.succ = ∑ i : Fin n, (e i : ℚ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hc_succ i
    rw [hc0, hstep, hcsum_nat, hW]
  have hc_nonneg : ∀ j : Fin (n+1), 0 ≤ c j := by
    intro j
    refine Fin.cases (motive := fun j => 0 ≤ c j) ?_ ?_ j
    · rw [hc0]; exact le_of_lt hL_pos
    · intro i; rw [hc_succ]; exact Nat.cast_nonneg _
  have hs_nonneg : ∀ j : Fin (n+1), 0 ≤ s j := by
    intro j
    show 0 ≤ ∑ k ∈ univ.filter (fun k => π k < π j), c k
    apply Finset.sum_nonneg
    intro k _; exact hc_nonneg k
  have hs_le : ∀ j : Fin (n+1), s j ≤ W - c j := by
    intro j
    have hnotmem : j ∉ univ.filter (fun k => π k < π j) := by simp
    have hjS : ∑ k ∈ insert j (univ.filter (fun k => π k < π j)), c k = c j + s j := by
      rw [Finset.sum_insert hnotmem]
    have hsub : insert j (univ.filter (fun k => π k < π j)) ⊆ (univ : Finset (Fin (n+1))) :=
      Finset.subset_univ _
    have hle : ∑ k ∈ insert j (univ.filter (fun k => π k < π j)), c k ≤ ∑ k ∈ univ, c k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hc_nonneg k)
    rw [hcsum] at hle
    linarith [hjS, hle]
  have ht0 : t 0 = (B:ℚ) := by
    show (W - c 0)/2 = (B:ℚ)
    rw [hc0, hW]
    ring
  have hs_bound : ∀ i : Fin n, (s i.succ - t i.succ)^2 ≤ (W/2)^2 := by
    intro i
    have hsle := hs_le i.succ
    have hsnn := hs_nonneg i.succ
    have hcnn := hc_nonneg i.succ
    have hcW : c i.succ ≤ W := by
      have h := Finset.single_le_sum (f := c) (fun k _ => hc_nonneg k) (Finset.mem_univ i.succ)
      rwa [hcsum] at h
    have htdef : t i.succ = (W - c i.succ)/2 := rfl
    have hWnn : 0 ≤ W/2 := by linarith
    have h1 : s i.succ - t i.succ ≤ W/2 := by rw [htdef]; linarith
    have h2 : -(W/2) ≤ s i.succ - t i.succ := by rw [htdef]; linarith
    have hprod : 0 ≤ (W/2 - (s i.succ - t i.succ)) * (W/2 + (s i.succ - t i.succ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hRsplit : R = (c 0)^2 * (s 0 - t 0)^2 + ∑ i : Fin n, (c i.succ)^2 * (s i.succ - t i.succ)^2 := by
    show (∑ j : Fin (n+1), (c j)^2 * (s j - t j)^2) = _
    rw [Fin.sum_univ_succ]
  have hR0 : (c 0)^2 * (s 0 - t 0)^2 = 0 := by
    have hst : s 0 - t 0 = 0 := by rw [h_s0, ht0]; ring
    rw [hst]; ring
  have hbound : ∑ i : Fin n, (c i.succ)^2 * (s i.succ - t i.succ)^2 ≤ ∑ i : Fin n, (e i)^2 * (W/2)^2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [hc_succ i]
    exact mul_le_mul_of_nonneg_left (hs_bound i) (by positivity)
  have hsum : ∑ i : Fin n, (e i)^2 * (W/2)^2 = sig * (W/2)^2 := by
    rw [← Finset.sum_mul]
  have hKW : sig * (W/2)^2 = K := by
    show sig * (W/2)^2 = sig * (L/2 + (B:ℚ))^2
    have hW2 : W/2 = L/2 + (B:ℚ) := by rw [hW]; ring
    rw [hW2]
  calc R = (c 0)^2 * (s 0 - t 0)^2 + ∑ i : Fin n, (c i.succ)^2 * (s i.succ - t i.succ)^2 := hRsplit
    _ = 0 + ∑ i : Fin n, (c i.succ)^2 * (s i.succ - t i.succ)^2 := by rw [hR0]
    _ = ∑ i : Fin n, (c i.succ)^2 * (s i.succ - t i.succ)^2 := by ring
    _ ≤ ∑ i : Fin n, (e i)^2 * (W/2)^2 := hbound
    _ = sig * (W/2)^2 := hsum
    _ = K := hKW
