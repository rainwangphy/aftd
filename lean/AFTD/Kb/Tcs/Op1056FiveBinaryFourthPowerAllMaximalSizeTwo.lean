import AFTD.Prelude

/-!
# op1056_five_binary_fourth_power_all_maximal_size_two

Topic: combinatorics   Node: 7a538899ab6a

Provenance: helper lemma.

The fourth power of a product of five binary complete graphs and any nonempty complete factor is well-covered, with every maximal independent set of size two.
-/

lemma op1056_five_binary_fourth_power_all_maximal_size_two_hammingDist_eq_sum
    (x y : Fin 5 → Bool) :
    hammingDist x y = ∑ i : Fin 5, if x i ≠ y i then 1 else 0 := by
  rw [hammingDist, Finset.card_filter]

lemma op1056_five_binary_fourth_power_all_maximal_size_two_sum_three
    (x y z : Fin 5 → Bool) :
    hammingDist x y + hammingDist x z + hammingDist y z ≤ 10 := by
  rw [op1056_five_binary_fourth_power_all_maximal_size_two_hammingDist_eq_sum,
    op1056_five_binary_fourth_power_all_maximal_size_two_hammingDist_eq_sum,
    op1056_five_binary_fourth_power_all_maximal_size_two_hammingDist_eq_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  trans ∑ _i : Fin 5, 2
  · apply Finset.sum_le_sum
    intro i _
    cases x i <;> cases y i <;> cases z i <;> decide
  · norm_num

lemma op1056_five_binary_fourth_power_all_maximal_size_two_complement
    (x : Fin 5 → Bool) : hammingDist (fun i => !x i) x = 5 := by
  rw [op1056_five_binary_fourth_power_all_maximal_size_two_hammingDist_eq_sum]
  simp

theorem op1056_five_binary_fourth_power_all_maximal_size_two
    (q : ℕ) (hq : 1 ≤ q) (C : Finset ((Fin 5 → Bool) × Fin q))
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      4 < hammingDist x.1 y.1 + (if x.2 = y.2 then 0 else 1))
    (hcover : ∀ x : (Fin 5 → Bool) × Fin q, ∃ y ∈ C,
      hammingDist x.1 y.1 + (if x.2 = y.2 then 0 else 1) ≤ 4) : C.card = 2 := by
  have hle : C.card ≤ 2 := by
    by_contra h
    have h3 : 2 < C.card := by omega
    rw [Finset.two_lt_card] at h3
    rcases h3 with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    have hdab : 4 ≤ hammingDist a.1 b.1 := by
      have h := hsep a ha b hb hab
      split_ifs at h <;> omega
    have hdac : 4 ≤ hammingDist a.1 c.1 := by
      have h := hsep a ha c hc hac
      split_ifs at h <;> omega
    have hdbc : 4 ≤ hammingDist b.1 c.1 := by
      have h := hsep b hb c hc hbc
      split_ifs at h <;> omega
    have hsum := op1056_five_binary_fourth_power_all_maximal_size_two_sum_three a.1 b.1 c.1
    omega
  have hnonempty : C.Nonempty := by
    let x0 : (Fin 5 → Bool) × Fin q := (fun _ => false, ⟨0, hq⟩)
    obtain ⟨y, hy, _⟩ := hcover x0
    exact ⟨y, hy⟩
  have hpos : 0 < C.card := Finset.card_pos.mpr hnonempty
  have hne1 : C.card ≠ 1 := by
    intro hcard
    rw [Finset.card_eq_one] at hcard
    rcases hcard with ⟨y, rfl⟩
    let x : (Fin 5 → Bool) × Fin q := (fun i => !y.1 i, y.2)
    obtain ⟨z, hz, hdist⟩ := hcover x
    simp only [Finset.mem_singleton] at hz
    subst z
    have hfive : hammingDist (fun i => !y.1 i) y.1 + (if y.2 = y.2 then 0 else 1) = 5 := by
      simp [op1056_five_binary_fourth_power_all_maximal_size_two_complement y.1]
    dsimp [x] at hdist
    omega
  omega
