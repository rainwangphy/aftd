import AFTD.Prelude
import AFTD.Kb.Tcs.FractionalExpectationThreshold
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# talagrand_family_fractional_expectation_threshold_ge

Topic: combinatorics   Node: a61d99d076a0

Provenance: helper lemma. arXiv:2612.46441 Proposition 1.5, proof Step 2

Let A and B be disjoint finite sets of size 1250 and 300, and let F be the family of all subsets S ⊆ A ∪ B with |S ∩ A| ≥ 3 and |S ∩ B| ≥ 1. Then the fractional expectation threshold of F satisfies q_f(F) ≥ 1/500.
-/

open Finset

def talagrand_family_fractional_expectation_threshold_ge_pairs {α : Type*} [DecidableEq α] (A B : Finset α) : Finset (Finset α) :=
  (A ×ˢ B).image (fun p => {p.1, p.2})

lemma talagrand_family_fractional_expectation_threshold_ge_pairs_mono {α : Type*} [DecidableEq α] {A A' B B' : Finset α} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    talagrand_family_fractional_expectation_threshold_ge_pairs A' B' ⊆ talagrand_family_fractional_expectation_threshold_ge_pairs A B := by
  intro T hT
  simp only [talagrand_family_fractional_expectation_threshold_ge_pairs, mem_image, mem_product] at hT ⊢
  rcases hT with ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hA hp.1, hB hp.2⟩, rfl⟩

lemma talagrand_family_fractional_expectation_threshold_ge_pairs_subset_powerset {α : Type*} [DecidableEq α] (A B : Finset α) :
    talagrand_family_fractional_expectation_threshold_ge_pairs A B ⊆ (A ∪ B).powerset := by
  intro T hT
  rw [mem_powerset]
  rw [talagrand_family_fractional_expectation_threshold_ge_pairs, mem_image] at hT
  rcases hT with ⟨⟨a, b⟩, hab, rfl⟩
  rw [mem_product] at hab
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_union_left _ hab.1
  · exact mem_union_right _ hab.2

lemma talagrand_family_fractional_expectation_threshold_ge_pairs_card_eq_two {α : Type*} [DecidableEq α] (A B : Finset α) (hAB : Disjoint A B) {T : Finset α} (hT : T ∈ talagrand_family_fractional_expectation_threshold_ge_pairs A B) :
    T.card = 2 := by
  simp only [talagrand_family_fractional_expectation_threshold_ge_pairs, mem_image, mem_product] at hT
  rcases hT with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  have hab : a ≠ b := fun h => disjoint_left.mp hAB ha (h ▸ hb)
  exact card_pair hab

lemma talagrand_family_fractional_expectation_threshold_ge_pairs_inter_subset_powerset {α : Type*} [DecidableEq α] (A B S : Finset α) :
    talagrand_family_fractional_expectation_threshold_ge_pairs (S ∩ A) (S ∩ B) ⊆ S.powerset := by
  intro T hT
  rw [mem_powerset]
  simp only [talagrand_family_fractional_expectation_threshold_ge_pairs, mem_image, mem_product] at hT
  rcases hT with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  rw [mem_inter] at ha hb
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ha.1
  · exact hb.1

lemma talagrand_family_fractional_expectation_threshold_ge_pairs_card {α : Type*} [DecidableEq α] (A B : Finset α) (hAB : Disjoint A B) :
    (talagrand_family_fractional_expectation_threshold_ge_pairs A B).card = A.card * B.card := by
  rw [talagrand_family_fractional_expectation_threshold_ge_pairs, card_image_of_injOn, card_product]
  intro ⟨a, b⟩ hab ⟨a', b'⟩ hab' (h : ({a, b} : Finset α) = {a', b'})
  rw [mem_coe, mem_product] at hab hab'
  have h1 : a ∈ ({a', b'} : Finset α) := by
    have : a ∈ ({a, b} : Finset α) := mem_insert_self a _
    rwa [h] at this
  have h2 : b ∈ ({a', b'} : Finset α) := by
    have : b ∈ ({a, b} : Finset α) := mem_insert_of_mem (mem_singleton_self b)
    rwa [h] at this
  simp only [mem_insert, mem_singleton] at h1 h2
  have h_not_b : a ≠ b' := fun heq => disjoint_right.mp hAB hab'.2 (heq ▸ hab.1)
  have h_not_a : b ≠ a' := fun heq => disjoint_left.mp hAB hab'.1 (heq ▸ hab.2)
  rcases h1 with rfl | h1
  · rcases h2 with h2 | rfl
    · exact False.elim (h_not_a h2)
    · rfl
  · exact False.elim (h_not_b h1)

/-- The fractional expectation threshold of the cross-pair family F is at least 1/500. -/
theorem talagrand_family_fractional_expectation_threshold_ge {α : Type*} [DecidableEq α] (A B : Finset α) (hAB : Disjoint A B) (hA : A.card = 1250) (hB : B.card = 300) : let F := (A ∪ B).powerset.filter (fun S => 3 ≤ (S ∩ A).card ∧ 1 ≤ (S ∩ B).card); (1 / 500 : ℝ) ≤ fractional_expectation_threshold (A ∪ B) F := by
  intro F
  rw [fractional_expectation_threshold]
  have h_bdd : BddAbove {p | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ g : Finset α → ℝ, (∀ T ∈ (A ∪ B).powerset, 0 ≤ g T) ∧
        (∀ S ∈ F, 1 ≤ ∑ T ∈ S.powerset, g T) ∧ ∑ T ∈ (A ∪ B).powerset, g T * p ^ T.card ≤ 1 / 2} := by
    use 1
    rintro p ⟨hp, -⟩
    exact hp.2
  apply le_csSup h_bdd
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  let g : Finset α → ℝ := fun T => if T ∈ talagrand_family_fractional_expectation_threshold_ge_pairs A B then 1 / 3 else 0
  use g
  refine ⟨?_, ?_, ?_⟩
  · intro T _
    dsimp [g]
    split_ifs <;> norm_num
  · intro S hS
    simp only [F, mem_filter, mem_powerset] at hS
    have hSA := hS.2.1
    have hSB := hS.2.2
    have hsub : talagrand_family_fractional_expectation_threshold_ge_pairs (S ∩ A) (S ∩ B) ⊆ S.powerset :=
      talagrand_family_fractional_expectation_threshold_ge_pairs_inter_subset_powerset A B S
    have hpos : ∀ T ∈ S.powerset, 0 ≤ g T := by
      intro T _
      dsimp [g]
      split_ifs <;> norm_num
    have h_le := sum_le_sum_of_subset_of_nonneg hsub (fun T hT _ => hpos T hT)
    have h_eq : ∑ T ∈ talagrand_family_fractional_expectation_threshold_ge_pairs (S ∩ A) (S ∩ B), g T =
        (talagrand_family_fractional_expectation_threshold_ge_pairs (S ∩ A) (S ∩ B)).card * (1 / 3 : ℝ) := by
      have hmono : talagrand_family_fractional_expectation_threshold_ge_pairs (S ∩ A) (S ∩ B) ⊆
          talagrand_family_fractional_expectation_threshold_ge_pairs A B :=
        talagrand_family_fractional_expectation_threshold_ge_pairs_mono inter_subset_right inter_subset_right
      have : ∀ T ∈ talagrand_family_fractional_expectation_threshold_ge_pairs (S ∩ A) (S ∩ B), g T = (1 / 3 : ℝ) := by
        intro T hT
        dsimp [g]
        rw [if_pos (hmono hT)]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    rw [h_eq] at h_le
    have hdisj : Disjoint (S ∩ A) (S ∩ B) := hAB.mono inter_subset_right inter_subset_right
    rw [talagrand_family_fractional_expectation_threshold_ge_pairs_card (S ∩ A) (S ∩ B) hdisj] at h_le
    have h_card : 3 ≤ (S ∩ A).card * (S ∩ B).card := by nlinarith
    have h3 : (3 : ℝ) ≤ ((S ∩ A).card * (S ∩ B).card : ℕ) := Nat.cast_le.mpr h_card
    nlinarith
  · have hsub : talagrand_family_fractional_expectation_threshold_ge_pairs A B ⊆ (A ∪ B).powerset :=
      talagrand_family_fractional_expectation_threshold_ge_pairs_subset_powerset A B
    rw [← sum_subset hsub]
    · have : ∀ T ∈ talagrand_family_fractional_expectation_threshold_ge_pairs A B,
          g T * (1 / 500 : ℝ) ^ T.card = (1 / 3 : ℝ) * (1 / 500 : ℝ) ^ 2 := by
        intro T hT
        have hg : g T = 1 / 3 := if_pos hT
        have hc : T.card = 2 := talagrand_family_fractional_expectation_threshold_ge_pairs_card_eq_two A B hAB hT
        rw [hg, hc]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, talagrand_family_fractional_expectation_threshold_ge_pairs_card A B hAB, hA, hB]
      norm_num
    · intro T _ hnotin
      have hg : g T = 0 := if_neg hnotin
      rw [hg, zero_mul]
