import AFTD.Prelude
import AFTD.Kb.Tcs.IsTrifferentCode
import AFTD.Kb.Tcs.TernaryBinaryFourthMoment
import AFTD.Kb.Tcs.TrifferentEmbedWord
import AFTD.Kb.Tcs.TrifferentIsBad
import AFTD.Kb.Tcs.TrifferentEmbedLetter

/-!
# trifferent_fourth_moment_le

Topic: information   Node: 7c15d9483d35

Provenance: formalization of a published result. Source: Girardi, Della Fiore, Lami & Dalai, arXiv:2612.20309, eq. (26)

For every ternary trifferent code $C$ and every real weight function $a$, the binary fourth moment of $a$ on $C$ is at most $3 \left(\sum_{x \in C} a(x)^2\right)^2$.
-/

lemma trifferent_fourth_moment_le_ite_sq_nonneg (P : Prop) [Decidable P] (x : ℝ) :
    0 ≤ if P then x ^ 2 else 0 := by
  split_ifs <;> positivity

lemma trifferent_fourth_moment_le_embed_letter_inj (a b : Fin 3) :
    trifferent_embed_letter a = trifferent_embed_letter b ↔ a = b := by
  revert a b; decide

lemma trifferent_fourth_moment_le_embed_letter_add_self (a : Fin 3) :
    trifferent_embed_letter a + trifferent_embed_letter a = 0 := by
  revert a; decide

lemma trifferent_fourth_moment_le_embed_letter_add_eq_zero (a b : Fin 3) :
    trifferent_embed_letter a + trifferent_embed_letter b = 0 ↔ a = b := by
  revert a b; decide

lemma trifferent_fourth_moment_le_embed_letter_sum_four (a b c d : Fin 3)
    (h : trifferent_embed_letter a + trifferent_embed_letter b =
         trifferent_embed_letter c + trifferent_embed_letter d) :
    ({a, b, c} : Finset (Fin 3)).card ≤ 2 := by
  revert a b c d; decide

lemma trifferent_fourth_moment_le_embed_word_inj {n : ℕ} (x y : Fin n → Fin 3)
    (h : trifferent_embed_word x = trifferent_embed_word y) : x = y := by
  funext i
  have hi : trifferent_embed_word x i = trifferent_embed_word y i := by rw [h]
  exact (trifferent_fourth_moment_le_embed_letter_inj (x i) (y i)).mp hi

lemma trifferent_fourth_moment_le_quadruple_cases {n : ℕ} {C : Finset (Fin n → Fin 3)}
    (hC : IsTrifferentCode C)
    {x y z w : Fin n → Fin 3} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (_hw : w ∈ C)
    (h : trifferent_embed_word x + trifferent_embed_word y =
         trifferent_embed_word z + trifferent_embed_word w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) ∨ (x = y ∧ z = w) := by
  by_cases hxy : x = y
  · subst hxy
    right; right
    refine ⟨rfl, ?_⟩
    have h1 : trifferent_embed_word x + trifferent_embed_word x = 0 := by
      funext i
      exact trifferent_fourth_moment_le_embed_letter_add_self (x i)
    rw [h1] at h
    funext i
    have hi : 0 = (trifferent_embed_word z + trifferent_embed_word w) i := by rw [← h]; rfl
    have hi' : trifferent_embed_letter (z i) + trifferent_embed_letter (w i) = 0 := hi.symm
    exact (trifferent_fourth_moment_le_embed_letter_add_eq_zero (z i) (w i)).mp hi'
  · have hbad : trifferent_is_bad x y z := by
      intro i
      have hi : (trifferent_embed_word x + trifferent_embed_word y) i =
                (trifferent_embed_word z + trifferent_embed_word w) i := by rw [h]
      exact trifferent_fourth_moment_le_embed_letter_sum_four (x i) (y i) (z i) (w i) hi
    have hnot_bad := hC x hx y hy z hz
    by_cases hyz : y = z
    · right; left
      refine ⟨?_, hyz⟩
      have hcan : trifferent_embed_word x = trifferent_embed_word w := by
        apply add_right_cancel (b := trifferent_embed_word y)
        rw [h, hyz, add_comm (trifferent_embed_word z)]
      exact trifferent_fourth_moment_le_embed_word_inj x w hcan
    · by_cases hxz : x = z
      · left
        refine ⟨hxz, ?_⟩
        have hcan : trifferent_embed_word y = trifferent_embed_word w := by
          apply add_left_cancel (a := trifferent_embed_word x)
          rw [h, hxz]
        exact trifferent_fourth_moment_le_embed_word_inj y w hcan
      · exfalso
        exact hnot_bad hxy hyz hxz hbad

lemma trifferent_fourth_moment_le_pointwise {n : ℕ} {C : Finset (Fin n → Fin 3)}
    (hC : IsTrifferentCode C) (a : (Fin n → Fin 3) → ℝ)
    {x y z w : Fin n → Fin 3} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hw : w ∈ C) :
    (if trifferent_embed_word x + trifferent_embed_word y =
        trifferent_embed_word z + trifferent_embed_word w then
      a x * a y * a z * a w else 0) ≤
    (if z = x then (a x) ^ 2 else 0) * (if w = y then (a y) ^ 2 else 0) +
    (if z = y then (a y) ^ 2 else 0) * (if w = x then (a x) ^ 2 else 0) +
    (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0) := by
  have hT1 : 0 ≤ (if z = x then (a x) ^ 2 else 0) * (if w = y then (a y) ^ 2 else 0) :=
    mul_nonneg (trifferent_fourth_moment_le_ite_sq_nonneg _ _)
               (trifferent_fourth_moment_le_ite_sq_nonneg _ _)
  have hT2 : 0 ≤ (if z = y then (a y) ^ 2 else 0) * (if w = x then (a x) ^ 2 else 0) :=
    mul_nonneg (trifferent_fourth_moment_le_ite_sq_nonneg _ _)
               (trifferent_fourth_moment_le_ite_sq_nonneg _ _)
  have hT3 : 0 ≤ (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0) :=
    mul_nonneg (trifferent_fourth_moment_le_ite_sq_nonneg _ _)
               (trifferent_fourth_moment_le_ite_sq_nonneg _ _)
  by_cases h_sum : trifferent_embed_word x + trifferent_embed_word y =
      trifferent_embed_word z + trifferent_embed_word w
  · rw [if_pos h_sum]
    rcases trifferent_fourth_moment_le_quadruple_cases hC hx hy hz hw h_sum with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos rfl, if_pos rfl]
      have : a x * a y * a x * a y = (a x) ^ 2 * (a y) ^ 2 := by ring
      rw [this]
      linarith [hT2, hT3]
    · rw [if_pos rfl, if_pos rfl]
      have : a x * a y * a y * a x = (a y) ^ 2 * (a x) ^ 2 := by ring
      rw [this]
      linarith [hT1, hT3]
    · rw [if_pos rfl, if_pos rfl]
      have : a x * a x * a z * a z = (a x) ^ 2 * (a z) ^ 2 := by ring
      rw [this]
      linarith [hT1, hT2]
  · rw [if_neg h_sum]
    linarith [hT1, hT2, hT3]

lemma trifferent_fourth_moment_le_sum_T1 {n : ℕ} (C : Finset (Fin n → Fin 3))
    (a : (Fin n → Fin 3) → ℝ) :
    (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
      (if z = x then (a x) ^ 2 else 0) * (if w = y then (a y) ^ 2 else 0)) =
    (∑ x ∈ C, (a x) ^ 2) ^ 2 := by
  have h1 : ∀ x ∈ C, ∀ y ∈ C,
      (∑ z ∈ C, ∑ w ∈ C,
        (if z = x then (a x) ^ 2 else 0) * (if w = y then (a y) ^ 2 else 0)) =
      (a x) ^ 2 * (a y) ^ 2 := by
    intro x hx y hy
    have hw : ∀ z,
        (∑ w ∈ C, (if z = x then (a x) ^ 2 else 0) * (if w = y then (a y) ^ 2 else 0)) =
        (if z = x then (a x) ^ 2 else 0) * (a y) ^ 2 := by
      intro z
      rw [← Finset.mul_sum]
      have : (∑ w ∈ C, (if w = y then (a y) ^ 2 else 0)) = (a y) ^ 2 := by
        rw [Finset.sum_ite_eq', if_pos hy]
      rw [this]
    simp_rw [hw]
    rw [← Finset.sum_mul]
    have : (∑ z ∈ C, (if z = x then (a x) ^ 2 else 0)) = (a x) ^ 2 := by
      rw [Finset.sum_ite_eq', if_pos hx]
    rw [this]
  have h2 : (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        (if z = x then (a x) ^ 2 else 0) * (if w = y then (a y) ^ 2 else 0)) =
      ∑ x ∈ C, ∑ y ∈ C, (a x) ^ 2 * (a y) ^ 2 := by
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    exact h1 x hx y hy
  rw [h2, sq, Finset.sum_mul]
  congr 1; ext x
  rw [Finset.mul_sum]

lemma trifferent_fourth_moment_le_sum_T2 {n : ℕ} (C : Finset (Fin n → Fin 3))
    (a : (Fin n → Fin 3) → ℝ) :
    (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
      (if z = y then (a y) ^ 2 else 0) * (if w = x then (a x) ^ 2 else 0)) =
    (∑ x ∈ C, (a x) ^ 2) ^ 2 := by
  have h1 : ∀ x ∈ C, ∀ y ∈ C,
      (∑ z ∈ C, ∑ w ∈ C,
        (if z = y then (a y) ^ 2 else 0) * (if w = x then (a x) ^ 2 else 0)) =
      (a x) ^ 2 * (a y) ^ 2 := by
    intro x hx y hy
    have hw : ∀ z,
        (∑ w ∈ C, (if z = y then (a y) ^ 2 else 0) * (if w = x then (a x) ^ 2 else 0)) =
        (if z = y then (a y) ^ 2 else 0) * (a x) ^ 2 := by
      intro z
      rw [← Finset.mul_sum]
      have : (∑ w ∈ C, (if w = x then (a x) ^ 2 else 0)) = (a x) ^ 2 := by
        rw [Finset.sum_ite_eq', if_pos hx]
      rw [this]
    simp_rw [hw]
    rw [← Finset.sum_mul]
    have : (∑ z ∈ C, (if z = y then (a y) ^ 2 else 0)) = (a y) ^ 2 := by
      rw [Finset.sum_ite_eq', if_pos hy]
    rw [this, mul_comm]
  have h2 : (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        (if z = y then (a y) ^ 2 else 0) * (if w = x then (a x) ^ 2 else 0)) =
      ∑ x ∈ C, ∑ y ∈ C, (a x) ^ 2 * (a y) ^ 2 := by
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    exact h1 x hx y hy
  rw [h2, sq, Finset.sum_mul]
  congr 1; ext x
  rw [Finset.mul_sum]

lemma trifferent_fourth_moment_le_sum_T3 {n : ℕ} (C : Finset (Fin n → Fin 3))
    (a : (Fin n → Fin 3) → ℝ) :
    (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
      (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) =
    (∑ x ∈ C, (a x) ^ 2) ^ 2 := by
  have h_inner : ∀ x y,
      (∑ z ∈ C, ∑ w ∈ C,
        (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) =
      (if y = x then (a x) ^ 2 else 0) * ∑ z ∈ C, (a z) ^ 2 := by
    intro x y
    have hw : ∀ z ∈ C,
        (∑ w ∈ C, (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) =
        (if y = x then (a x) ^ 2 else 0) * (a z) ^ 2 := by
      intro z hz
      rw [← Finset.mul_sum]
      have : (∑ w ∈ C, (if w = z then (a z) ^ 2 else 0)) = (a z) ^ 2 := by
        rw [Finset.sum_ite_eq', if_pos hz]
      rw [this]
    have hz : (∑ z ∈ C, ∑ w ∈ C,
        (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) =
        ∑ z ∈ C, ((if y = x then (a x) ^ 2 else 0) * (a z) ^ 2) := by
      apply Finset.sum_congr rfl; exact hw
    rw [hz, ← Finset.mul_sum]
  have h_mid : ∀ x ∈ C,
      (∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) =
      (a x) ^ 2 * ∑ z ∈ C, (a z) ^ 2 := by
    intro x hx
    have : (∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
          (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) =
        ∑ y ∈ C, ((if y = x then (a x) ^ 2 else 0) * ∑ z ∈ C, (a z) ^ 2) := by
      apply Finset.sum_congr rfl; intro y hy; exact h_inner x y
    rw [this, ← Finset.sum_mul]
    have : (∑ y ∈ C, if y = x then (a x) ^ 2 else 0) = (a x) ^ 2 := by
      rw [Finset.sum_ite_eq', if_pos hx]
    rw [this]
  have h_outer : (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) =
      ∑ x ∈ C, ((a x) ^ 2 * ∑ z ∈ C, (a z) ^ 2) := by
    apply Finset.sum_congr rfl; intro x hx; exact h_mid x hx
  rw [h_outer, ← Finset.sum_mul, sq]

/-- For trifferent codes, the binary fourth moment is bounded by three times the squared L2 norm. -/
theorem trifferent_fourth_moment_le {n : ℕ} {C : Finset (Fin n → Fin 3)} (hC : IsTrifferentCode C)
    (a : (Fin n → Fin 3) → ℝ) :
    ternary_binary_fourth_moment C a ≤ 3 * (∑ x ∈ C, (a x) ^ 2) ^ 2 := by
  dsimp [ternary_binary_fourth_moment]
  have h_le :
      (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        if trifferent_embed_word x + trifferent_embed_word y =
            trifferent_embed_word z + trifferent_embed_word w then
          a x * a y * a z * a w else 0) ≤
      ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        ((if z = x then (a x) ^ 2 else 0) * (if w = y then (a y) ^ 2 else 0) +
         (if z = y then (a y) ^ 2 else 0) * (if w = x then (a x) ^ 2 else 0) +
         (if y = x then (a x) ^ 2 else 0) * (if w = z then (a z) ^ 2 else 0)) := by
    apply Finset.sum_le_sum; intro x hx
    apply Finset.sum_le_sum; intro y hy
    apply Finset.sum_le_sum; intro z hz
    apply Finset.sum_le_sum; intro w hw
    exact trifferent_fourth_moment_le_pointwise hC a hx hy hz hw
  refine h_le.trans ?_
  simp_rw [Finset.sum_add_distrib]
  rw [trifferent_fourth_moment_le_sum_T1,
      trifferent_fourth_moment_le_sum_T2,
      trifferent_fourth_moment_le_sum_T3]
  ring_nf
  rfl
