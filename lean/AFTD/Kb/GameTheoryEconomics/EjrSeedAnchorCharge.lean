import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_anchor_charge

Topic: social_choice   Node: 9f06df7cc1c7

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Experiment 95015, testing the rounding of dual loads for ejr_prepaid_seed_alternative. This concerns the array calculation. It leaves the unrestricted alternative open.

If each anchor is bought at most once, each unbought anchor has a full fee and all variable claims have full fees, the resulting total capacity charge is at least the fee times the remaining twelve minus the number of purchases. Both sides count twice to allow half-doses.
-/

open Finset

theorem ejr_seed_anchor_charge
    (b : Fin 3 → ℕ) (hb : ∀ i, b i ≤ 1)
    (q A : ℕ) (V : Fin 18 → ℕ) (p : Fin 3 → Finset (Fin 18) → ℕ)
    (anchor : ∀ i, b i = 0 →
      q ≤ A + ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6, p i J)
    (moves : ∀ j, q ≤ V j + ∑ i, ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6,
        if j ∈ J then p i J else 0) :
    2*(12 - ∑ i, b i)*q ≤
      2*(3 - ∑ i, b i)*A + (∑ j, V j) +
      2*∑ i, (4-b i)*(∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6, p i J) := by
  let X := (univ : Finset (Fin 18)).powersetCard 6
  let a := fun i => ∑ J ∈ X, p i J
  have mv : 18*q ≤ (∑ j, V j) + 6*∑ i, a i := by
    have z := sum_le_sum fun j (_ : j ∈ univ) => moves j
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib] at z
    refine z.trans (Nat.add_le_add_left ?_ _)
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro i _
    change (∑ j, ∑ J ∈ X, if j ∈ J then p i J else 0) ≤ 6*(∑ J ∈ X, p i J)
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro J h
    have e : (univ.filter fun j => j ∈ J) = J := by ext; simp
    rw [← sum_filter,e,sum_const,smul_eq_mul,(mem_powersetCard.mp h).2]
  have ar (i) (_ : i ∈ univ) :
      (1-b i)*q + 3*a i ≤ (1-b i)*A+(4-b i)*a i := by
    rcases Nat.eq_zero_or_pos (b i) with h|h
    · have v : q ≤ A + a i := anchor i h
      rw [h]
      omega
    have e : b i = 1 := by have := hb i; omega
    rw [e]
    omega
  have z := sum_le_sum ar
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← mul_sum] at z
  have e : (∑ i, (1-b i)) = 3 - ∑ i, b i := by
    rw [sum_tsub_distrib univ (f := fun _ => (1 : ℕ)) (g := b) (fun i _ => hb i),sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have le := sum_le_sum fun i (_ : i ∈ univ) => hb i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at le
  have eq : 12 - (∑ i, b i) = 9+(3 - ∑ i, b i) := by omega
  rw [e] at z
  rw [eq]
  change _ ≤ _ + 2*∑ i, (4-b i)*a i
  linarith only [mv,z]
