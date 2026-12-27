import AFTD.Prelude

/-!
# condorcet_oblivious_collision

Topic: social_choice   Node: 35e79e4ce4cb

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Used for condorcet_oblivious_three_shared.

For a prime p and four independent uniform tags in (Z/p)^5, the expected indicator that some two different inputs agree in any coordinate is at most 80/p.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_collision (p : ℕ) [Fact p.Prime] :
    (𝔼 x : Fin 4 → Fin 5 → ZMod p,
      if ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 5, x i k ≠ x j k then (0 : ℝ) else 1)
      ≤ 80 / (p : ℝ) := by
  classical
  let T := Fin 4 → Fin 5 → ZMod p
  let J := Fin 4 × Fin 4 × Fin 5
  let hit (u : J) (x : T) : ℝ :=
    if u.1 ≠ u.2.1 ∧ x u.1 u.2.2 = x u.2.1 u.2.2 then 1 else 0
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have one (u : J) : (𝔼 x : T, hit u x) ≤ 1 / (p : ℝ) := by
    rcases u with ⟨i,j,k⟩
    by_cases hij : i = j
    · subst j
      simp only [hit, ne_eq, not_true_eq_false, false_and, if_false, expect_const_zero]
      positivity
    -- Translating row i by b takes the zero difference to b.
    have shift (b : ZMod p) :
        (𝔼 x : T, hit (i,j,k) x) =
          𝔼 x : T, if x i k - x j k = b then (1 : ℝ) else 0 := by
      let v : T := fun l _ => if l = i then b else 0
      refine Fintype.expect_equiv (Equiv.addRight v) _ _ ?_
      intro x
      change hit (i,j,k) x = if (x + v) i k - (x + v) j k = b then (1 : ℝ) else 0
      change hit (i,j,k) x = if x i k + (if i=i then b else 0) - (x j k + (if j=i then b else 0)) = b then (1 : ℝ) else 0
      simp [hit, hij, Ne.symm hij, add_sub_right_comm, sub_eq_zero]
    apply le_of_eq
    apply (eq_div_iff hp.ne').mpr
    calc
      _ = ∑ _b : ZMod p, 𝔼 x : T, hit (i,j,k) x := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]
      _ = ∑ b : ZMod p, 𝔼 x : T, if x i k - x j k = b then (1 : ℝ) else 0 :=
        sum_congr rfl fun b _ => shift b
      _ = 1 := by
        rw [← expect_sum_comm]
        simp
  have pos (x : T) (u : J) : 0 ≤ hit u x := by
    unfold hit
    split <;> norm_num
  calc
    _ ≤ 𝔼 x : T, ∑ u : J, hit u x := by
      refine expect_le_expect fun x _ => ?_
      split
      · exact sum_nonneg fun u _ => pos x u
      · next h =>
        push Not at h
        obtain ⟨i,j,hij,k,he⟩ := h
        have hl := single_le_sum (f := fun u : J => hit u x)
          (fun u _ => pos x u) (mem_univ (i,j,k))
        have hw : hit (i,j,k) x = 1 := if_pos ⟨hij,he⟩
        exact hw.symm.le.trans hl
    _ = ∑ u : J, 𝔼 x : T, hit u x := expect_sum_comm _ _ _
    _ ≤ ∑ _u : J, 1 / (p : ℝ) := sum_le_sum fun u _ => one u
    _ = 80 / (p : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      norm_num [J, Fintype.card_prod, Fintype.card_fin] <;> ring
