import AFTD.Prelude

/-!
# op1056_binary_six_last_check_impossible

Topic: combinatorics   Node: 88c708a8e59f

Provenance: helper lemma.

A binary four-coordinate prefix cannot be extended by one binary check and one six-valued check to a code of minimum Hamming distance three. Thus the proposed full-prefix construction fails for the last failed coordinate of the product with five binary factors and one six-valued factor.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

private theorem cube4_common_neighbor :
    ∀ x y : Fin 4 → Bool, hammingDist x y = 2 →
      ∃ z : Fin 4 → Bool, hammingDist x z = 1 ∧ hammingDist y z = 1 := by
  decide

private theorem cube4_three_close :
    ∀ x y z : Fin 4 → Bool, x ≠ y → x ≠ z → y ≠ z →
      hammingDist x y ≤ 2 ∨ hammingDist x z ≤ 2 ∨ hammingDist y z ≤ 2 := by
  decide

theorem op1056_binary_six_last_check_impossible :
    ¬ ∃ f : (Fin 4 → Bool) → Bool, ∃ g : (Fin 4 → Bool) → Fin 6,
      ∀ x y, x ≠ y →
        2 < hammingDist x y + (if f x = f y then 0 else 1) +
          (if g x = g y then 0 else 1) := by
  classical
  rintro ⟨f, g, h⟩
  have hedge (x y : Fin 4 → Bool) (hd : hammingDist x y = 1) : f x ≠ f y := by
    have hne : x ≠ y := by intro he; subst y; simp at hd
    have hh := h x y hne
    intro he
    simp only [he, if_true, Nat.add_zero, hd] at hh
    split_ifs at hh <;> omega
  have htwo (x y : Fin 4 → Bool) (hd : hammingDist x y = 2) : f x = f y := by
    obtain ⟨z, hxz, hyz⟩ := cube4_common_neighbor x y hd
    have hp := hedge x z hxz
    have hq := hedge y z hyz
    cases hx : f x <;> cases hy : f y <;> cases hz : f z <;> simp_all
  have hcolor (x y : Fin 4 → Bool) (hne : x ≠ y) (hd : hammingDist x y ≤ 2) :
      g x ≠ g y := by
    have hh := h x y hne
    have hdpos := hammingDist_pos.mpr hne
    intro he
    simp only [he, if_true, Nat.add_zero] at hh
    by_cases hdist : hammingDist x y = 2
    · have hf := htwo x y hdist
      simp only [hf, if_true, Nat.add_zero] at hh
      omega
    · have : hammingDist x y = 1 := by omega
      split_ifs at hh <;> omega
  obtain ⟨v, hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g (n := 2) (by decide)
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hv
  have hxv : g x = v := (Finset.mem_filter.mp hx).2
  have hyv : g y = v := (Finset.mem_filter.mp hy).2
  have hzv : g z = v := (Finset.mem_filter.mp hz).2
  have hxy' : g x = g y := hxv.trans hyv.symm
  have hxz' : g x = g z := hxv.trans hzv.symm
  have hyz' : g y = g z := hyv.trans hzv.symm
  rcases cube4_three_close x y z hxy hxz hyz with hxy2 | hxz2 | hyz2
  · exact hcolor x y hxy hxy2 hxy'
  · exact hcolor x z hxz hxz2 hxz'
  · exact hcolor y z hyz hyz2 hyz'
