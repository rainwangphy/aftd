import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequenceProperties
import AFTD.Kb.NumberTheory.MinimalZeroSumMergePair
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdLtTwice
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.DavenportBoxExtremalSequence
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum

/-!
# davenport_box_five_support_three_below

Topic: elementary_number_theory   Node: 5c9eea99f7fd

Provenance: helper lemma. OP-197, extending the extremal construction of arXiv:2610.16562, Section 2.

For every radius m≥2 the square admits a minimal zero-sum multiset with exactly five distinct vectors and length 4m²−q(m)−3.
-/

theorem davenport_box_five_support_three_below_merge_three {G : Type*} [AddCommMonoid G]
    (a b c d e : G) (r : Multiset G)
    (h : multiset_is_minimal_zero_sum (a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ r)) :
    multiset_is_minimal_zero_sum ((a + b) ::ₘ ((c + d) + e) ::ₘ r) := by
  have h1 : multiset_is_minimal_zero_sum ((a + b) ::ₘ c ::ₘ d ::ₘ e ::ₘ r) :=
    minimal_zero_sum_merge_pair a b (c ::ₘ d ::ₘ e ::ₘ r) h
  have heq1 : (a + b) ::ₘ c ::ₘ d ::ₘ e ::ₘ r = c ::ₘ d ::ₘ (a + b) ::ₘ e ::ₘ r := by
    rw [Multiset.cons_swap (a+b) c, Multiset.cons_swap (a+b) d]
  rw [heq1] at h1
  have h2 : multiset_is_minimal_zero_sum ((c + d) ::ₘ (a + b) ::ₘ e ::ₘ r) :=
    minimal_zero_sum_merge_pair c d ((a + b) ::ₘ e ::ₘ r) h1
  have heq2 : (c + d) ::ₘ (a + b) ::ₘ e ::ₘ r = (c + d) ::ₘ e ::ₘ (a + b) ::ₘ r := by
    rw [Multiset.cons_swap (a+b) e]
  rw [heq2] at h2
  have h3 : multiset_is_minimal_zero_sum (((c + d) + e) ::ₘ (a + b) ::ₘ r) :=
    minimal_zero_sum_merge_pair (c + d) e ((a + b) ::ₘ r) h2
  rw [Multiset.cons_swap ((c+d)+e) (a+b)] at h3
  exact h3

lemma davenport_box_five_support_three_below_decomp1 {α : Type*} [DecidableEq α] (i j k : ℕ) (A B C : α)
    (hi : 1 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hab : A ≠ B) (hbc : B ≠ C) (hac : A ≠ C) :
    Multiset.replicate i A + Multiset.replicate j B + Multiset.replicate k C =
    B ::ₘ C ::ₘ A ::ₘ B ::ₘ C ::ₘ
      (Multiset.replicate (i - 1) A + Multiset.replicate (j - 2) B + Multiset.replicate (k - 2) C) := by
  ext x
  simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate]
  rcases eq_or_ne x A with rfl | hxA
  · simp [hab, hac, hab.symm, hac.symm]; omega
  · rcases eq_or_ne x B with rfl | hxB
    · simp [hab, hbc, hab.symm, hbc.symm]; omega
    · rcases eq_or_ne x C with rfl | hxC
      · simp [hac, hbc, hac.symm, hbc.symm]; omega
      · simp [hxA, hxB, hxC, Ne.symm hxA, Ne.symm hxB, Ne.symm hxC]

lemma davenport_box_five_support_three_below_decomp2 {α : Type*} [DecidableEq α] (i j k : ℕ) (A B C : α)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 2 ≤ k)
    (hab : A ≠ B) (hbc : B ≠ C) (hac : A ≠ C) :
    Multiset.replicate i A + Multiset.replicate j B + Multiset.replicate k C =
    A ::ₘ C ::ₘ A ::ₘ B ::ₘ C ::ₘ
      (Multiset.replicate (i - 2) A + Multiset.replicate (j - 1) B + Multiset.replicate (k - 2) C) := by
  ext x
  simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate]
  rcases eq_or_ne x A with rfl | hxA
  · simp [hab, hac, hab.symm, hac.symm]; omega
  · rcases eq_or_ne x B with rfl | hxB
    · simp [hab, hbc, hab.symm, hbc.symm]; omega
    · rcases eq_or_ne x C with rfl | hxC
      · simp [hac, hbc, hac.symm, hbc.symm]; omega
      · simp [hxA, hxB, hxC, Ne.symm hxA, Ne.symm hxB, Ne.symm hxC]

lemma davenport_box_five_support_three_below_finset_card {α : Type*} [DecidableEq α] (A B C D E : α)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hAE : A ≠ E)
    (hBC : B ≠ C) (hBD : B ≠ D) (hBE : B ≠ E)
    (hCD : C ≠ D) (hCE : C ≠ E)
    (hDE : D ≠ E) :
    ({D, E, A, B, C} : Finset α).card = 5 := by
  have : D ∉ ({E, A, B, C} : Finset α) := by
    simp [hDE, hAD.symm, hBD.symm, hCD.symm]
  rw [Finset.card_insert_of_notMem this]
  have : E ∉ ({A, B, C} : Finset α) := by
    simp [hAE.symm, hBE.symm, hCE.symm]
  rw [Finset.card_insert_of_notMem this]
  have : A ∉ ({B, C} : Finset α) := by
    simp [hAB, hAC]
  rw [Finset.card_insert_of_notMem this]
  have : B ∉ ({C} : Finset α) := by
    simp [hBC]
  rw [Finset.card_insert_of_notMem this]
  simp

lemma davenport_box_five_support_three_below_toFinset {α : Type*} [DecidableEq α] (A B C D E : α)
    (i' j' k' : ℕ) (hi : 0 < i') (hj : 0 < j') (hk : 0 < k') :
    (D ::ₘ E ::ₘ (Multiset.replicate i' A + Multiset.replicate j' B + Multiset.replicate k' C)).toFinset =
    {D, E, A, B, C} := by
  ext x
  simp only [Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate,
    Finset.mem_insert, Finset.mem_singleton]
  simp [ne_of_gt hi, ne_of_gt hj, ne_of_gt hk]
  tauto

lemma davenport_box_five_support_three_below_box {α : Type*} [DecidableEq α] (box : Finset α) (A B C D E : α)
    (i' j' k' : ℕ)
    (hA : A ∈ box) (hB : B ∈ box) (hC : C ∈ box) (hD : D ∈ box) (hE : E ∈ box) :
    ∀ v ∈ (D ::ₘ E ::ₘ (Multiset.replicate i' A + Multiset.replicate j' B + Multiset.replicate k' C)),
      v ∈ box := by
  intro v hv
  simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate] at hv
  rcases hv with rfl | rfl | (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · exact hD
  · exact hE
  · exact hA
  · exact hB
  · exact hC

theorem davenport_box_five_support_three_below (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Multiset (ℤ × ℤ), multiset_is_minimal_zero_sum s ∧ (∀ v ∈ s,v ∈ int_box_two m) ∧ s.toFinset.card=5 ∧ s.card=4*m^2-nat_least_prime_not_dvd m-3 := by
  classical
  let q := nat_least_prime_not_dvd m
  let s0 := davenport_box_extremal_sequence m
  let A : ℤ × ℤ := (m, m)
  let B : ℤ × ℤ := (-(m:ℤ), (m:ℤ)-1)
  let C : ℤ × ℤ := ((m:ℤ)-q, -(m:ℤ))
  let i := q * (m - 1) + m
  let j := 2 * m^2 - m * q
  let k := 2 * m^2 - m
  have hs0 : s0 = Multiset.replicate i A + Multiset.replicate j B + Multiset.replicate k C := rfl
  obtain ⟨hmin0, hbox0, hcard0⟩ := davenport_box_extremal_sequence_properties m hm
  have hs0_card : s0.card = 4 * m^2 - q := hcard0
  have hq_prime := (nat_least_prime_not_dvd_spec_and_bounds m hm).1
  have hq : 2 ≤ q := hq_prime.two_le
  have hq2 : q < 2 * m := nat_least_prime_not_dvd_lt_twice m hm
  have hAB : A ≠ B := by intro h; have := congrArg Prod.snd h; dsimp [A, B] at this; omega
  have hAC : A ≠ C := by intro h; have := congrArg Prod.snd h; dsimp [A, C] at this; omega
  have hBC : B ≠ C := by intro h; have := congrArg Prod.snd h; dsimp [B, C] at this; omega
  have hAbox : A ∈ int_box_two m := by
    simp only [int_box_two, Finset.mem_product, Finset.mem_Icc, A]; omega
  have hBbox : B ∈ int_box_two m := by
    simp only [int_box_two, Finset.mem_product, Finset.mem_Icc, B]; omega
  have hCbox : C ∈ int_box_two m := by
    simp only [int_box_two, Finset.mem_product, Finset.mem_Icc, C]; omega
  by_cases hqm : q ≤ m
  · let D : ℤ × ℤ := B + C
    let E : ℤ × ℤ := A + B + C
    have hDbox : D ∈ int_box_two m := by
      simp only [int_box_two, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add, B, C, D]
      omega
    have hEbox : E ∈ int_box_two m := by
      simp only [int_box_two, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add, A, B, C, E]
      omega
    have hdist : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ A ≠ E ∧ B ≠ C ∧ B ≠ D ∧ B ≠ E ∧ C ≠ D ∧ C ≠ E ∧ D ≠ E := by
      refine ⟨hAB, hAC, ?_, ?_, hBC, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp [A, B, C, D, E] at h1 h2
        omega
    rcases hdist with ⟨-, -, hAD, hAE, -, hBD, hBE, hCD, hCE, hDE⟩
    have hi_ge : 2 ≤ i := by
      have : 1 ≤ m - 1 := by omega
      have : q * 1 ≤ q * (m - 1) := Nat.mul_le_mul_left q this
      dsimp [i]; omega
    have hj_ge : 3 ≤ j := by
      have hmq : m * q ≤ m * m := Nat.mul_le_mul_left m hqm
      have hmm : m * m ≤ m^2 := by nlinarith
      have h1 : m * q + 4 ≤ 2 * m^2 := by nlinarith
      dsimp [j]; omega
    have hk_ge : 3 ≤ k := by
      have h2 : m + 3 ≤ 2 * m^2 := by nlinarith
      dsimp [k]; omega
    let r := Multiset.replicate (i - 1) A + Multiset.replicate (j - 2) B + Multiset.replicate (k - 2) C
    have hdecomp : s0 = B ::ₘ C ::ₘ A ::ₘ B ::ₘ C ::ₘ r := by
      rw [hs0]
      exact davenport_box_five_support_three_below_decomp1 i j k A B C (by omega) (by omega) (by omega) hAB hBC hAC
    let s := D ::ₘ E ::ₘ r
    have hs_min : multiset_is_minimal_zero_sum s := by
      have hmin_decomp : multiset_is_minimal_zero_sum (B ::ₘ C ::ₘ A ::ₘ B ::ₘ C ::ₘ r) := by
        rw [← hdecomp]; exact hmin0
      exact davenport_box_five_support_three_below_merge_three B C A B C r hmin_decomp
    have hs_box : ∀ v ∈ s, v ∈ int_box_two m :=
      davenport_box_five_support_three_below_box (int_box_two m) A B C D E (i - 1) (j - 2) (k - 2)
        hAbox hBbox hCbox hDbox hEbox
    have hs_fin : s.toFinset.card = 5 := by
      have hto : s.toFinset = {D, E, A, B, C} :=
        davenport_box_five_support_three_below_toFinset A B C D E (i - 1) (j - 2) (k - 2) (by omega) (by omega) (by omega)
      rw [hto]
      exact davenport_box_five_support_three_below_finset_card A B C D E hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    have hs_card : s.card = 4 * m^2 - q - 3 := by
      have hsc : s.card = 2 + (i - 1) + (j - 2) + (k - 2) := by
        simp only [s, r, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
      have hc0 : s0.card = i + j + k := by
        simp only [hs0, Multiset.card_add, Multiset.card_replicate]
      omega
    exact ⟨s, hs_min, hs_box, hs_fin, hs_card⟩
  · have hqm' : m < q := by omega
    let D : ℤ × ℤ := A + C
    let E : ℤ × ℤ := A + B + C
    have hDbox : D ∈ int_box_two m := by
      simp only [int_box_two, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add, A, C, D]
      omega
    have hEbox : E ∈ int_box_two m := by
      simp only [int_box_two, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add, A, B, C, E]
      omega
    have hdist : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ A ≠ E ∧ B ≠ C ∧ B ≠ D ∧ B ≠ E ∧ C ≠ D ∧ C ≠ E ∧ D ≠ E := by
      refine ⟨hAB, hAC, ?_, ?_, hBC, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp [A, B, C, D, E] at h1 h2
        omega
    rcases hdist with ⟨-, -, hAD, hAE, -, hBD, hBE, hCD, hCE, hDE⟩
    have hi_ge : 3 ≤ i := by
      have : 1 ≤ m - 1 := by omega
      have : q * 1 ≤ q * (m - 1) := Nat.mul_le_mul_left q this
      dsimp [i]; omega
    have hj_ge : 2 ≤ j := by
      have : q + 1 ≤ 2 * m := by omega
      have := Nat.mul_le_mul_left m this
      have h1 : m * q + 2 ≤ 2 * m^2 := by nlinarith
      dsimp [j]; omega
    have hk_ge : 3 ≤ k := by
      have h2 : m + 3 ≤ 2 * m^2 := by nlinarith
      dsimp [k]; omega
    let r := Multiset.replicate (i - 2) A + Multiset.replicate (j - 1) B + Multiset.replicate (k - 2) C
    have hdecomp : s0 = A ::ₘ C ::ₘ A ::ₘ B ::ₘ C ::ₘ r := by
      rw [hs0]
      exact davenport_box_five_support_three_below_decomp2 i j k A B C (by omega) (by omega) (by omega) hAB hBC hAC
    let s := D ::ₘ E ::ₘ r
    have hs_min : multiset_is_minimal_zero_sum s := by
      have hmin_decomp : multiset_is_minimal_zero_sum (A ::ₘ C ::ₘ A ::ₘ B ::ₘ C ::ₘ r) := by
        rw [← hdecomp]; exact hmin0
      exact davenport_box_five_support_three_below_merge_three A C A B C r hmin_decomp
    have hs_box : ∀ v ∈ s, v ∈ int_box_two m :=
      davenport_box_five_support_three_below_box (int_box_two m) A B C D E (i - 2) (j - 1) (k - 2)
        hAbox hBbox hCbox hDbox hEbox
    have hs_fin : s.toFinset.card = 5 := by
      have hto : s.toFinset = {D, E, A, B, C} :=
        davenport_box_five_support_three_below_toFinset A B C D E (i - 2) (j - 1) (k - 2) (by omega) (by omega) (by omega)
      rw [hto]
      exact davenport_box_five_support_three_below_finset_card A B C D E hAB hAC hAD hAE hBC hBD hBE hCD hCE hDE
    have hs_card : s.card = 4 * m^2 - q - 3 := by
      have hsc : s.card = 2 + (i - 2) + (j - 1) + (k - 2) := by
        simp only [s, r, Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
      have hc0 : s0.card = i + j + k := by
        simp only [hs0, Multiset.card_add, Multiset.card_replicate]
      omega
    exact ⟨s, hs_min, hs_box, hs_fin, hs_card⟩
