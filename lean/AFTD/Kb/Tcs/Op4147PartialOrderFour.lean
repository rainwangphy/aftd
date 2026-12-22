import AFTD.Prelude
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op_4147_partial_order_four

Topic: combinatorics   Node: e09db2142670

Provenance: helper lemma. knowledgebase

For q = 4, N = 21, r = 2, and a = 5, for any primitive 21-st root of unity ζ in a field of characteristic 2, putting D = {j ∈ ℤ/21 : (ζ^j)^5 + ζ^j + 1 = 0}, there exist shifts s₀ = 0 and s₁ in ℤ/21 such that s₀ + D and s₁ + 5D are disjoint.
-/

lemma op_4147_partial_order_four_D_mem_class
    {K : Type*} [Field K] [CharP K 2]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 21) (j : ZMod 21)
    (hj : (ζ ^ j.val)^5 + ζ ^ j.val + 1 = 0) :
    j ∈ ({7, 14, 3, 6, 9, 12, 15, 18} : Finset (ZMod 21)) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h11 : (1 : K) + 1 = 0 := by
    have htwo : (2 : K) = (1 : K) + 1 := by norm_num [Nat.cast_ofNat]
    rw [htwo] at h2
    exact h2
  let x : K := ζ ^ j.val
  change x^5 + x + 1 = 0 at hj
  have hfac : (x^2 + x + 1) * (x^3 + x^2 + 1) = 0 := by
    rw [← hj]
    ring_nf
    simp [h2]
  have hxne : x ≠ 1 := by
    intro hx1
    rw [hx1] at hfac
    simp [h11] at hfac
  have hmul1 : ∀ (t : K), t + 1 = 0 → t = 1 := by
    intro t ht
    have hc := congrArg (fun u : K => u + 1) ht
    simpa [add_assoc, h11] using hc
  rcases mul_eq_zero.mp hfac with hq2 | hq3
  · have hx3 : x^3 = 1 := by
      have hid : (x^2 + x + 1) * (x + 1) = x^3 + 1 := by
        ring_nf; simp [h2]
      have hzero : x^3 + 1 = 0 := by rw [← hid, hq2, zero_mul]
      exact hmul1 (x^3) hzero
    have hp : ζ ^ (3 * j.val) = 1 := by
      calc ζ ^ (3 * j.val) = ζ ^ (j.val * 3) := by rw [Nat.mul_comm]
        _ = (ζ ^ j.val)^3 := by rw [pow_mul]
        _ = 1 := hx3
    have hdiv : 21 ∣ 3 * j.val := (hζ.pow_eq_one_iff_dvd (3 * j.val)).mp hp
    have hjlt : j.val < 21 := ZMod.val_lt j
    rcases hdiv with ⟨k, hk⟩
    have hcases : j.val = 0 ∨ j.val = 7 ∨ j.val = 14 := by omega
    rcases hcases with h0 | h7 | h14
    · exfalso; apply hxne; simp [x, h0]
    · have hj7 : j = (7 : ZMod 21) := by
        simpa [h7] using (ZMod.natCast_zmod_val j).symm
      simp [hj7]
    · have hj14 : j = (14 : ZMod 21) := by
        simpa [h14] using (ZMod.natCast_zmod_val j).symm
      simp [hj14]
  · have hid : (x^3 + x^2 + 1) * (x^4 + x^3 + x^2 + 1) = x^7 + 1 := by
      ring_nf; simp [h2]
    have hzero : x^7 + 1 = 0 := by rw [← hid, hq3, zero_mul]
    have hx7 : x^7 = 1 := hmul1 (x^7) hzero
    have hp : ζ ^ (7 * j.val) = 1 := by
      calc ζ ^ (7 * j.val) = ζ ^ (j.val * 7) := by rw [Nat.mul_comm]
        _ = (ζ ^ j.val)^7 := by rw [pow_mul]
        _ = 1 := hx7
    have hdiv : 21 ∣ 7 * j.val := (hζ.pow_eq_one_iff_dvd (7 * j.val)).mp hp
    have hjlt : j.val < 21 := ZMod.val_lt j
    rcases hdiv with ⟨k, hk⟩
    have hcases : j.val = 0 ∨ j.val = 3 ∨ j.val = 6 ∨
        j.val = 9 ∨ j.val = 12 ∨ j.val = 15 ∨ j.val = 18 := by omega
    rcases hcases with h0 | h3 | h6 | h9 | h12 | h15 | h18
    · exfalso; apply hxne; simp [x, h0]
    · have hj : j = (3 : ZMod 21) := by
        simpa [h3] using (ZMod.natCast_zmod_val j).symm
      simp [hj]
    · have hj : j = (6 : ZMod 21) := by
        simpa [h6] using (ZMod.natCast_zmod_val j).symm
      simp [hj]
    · have hj : j = (9 : ZMod 21) := by
        simpa [h9] using (ZMod.natCast_zmod_val j).symm
      simp [hj]
    · have hj : j = (12 : ZMod 21) := by
        simpa [h12] using (ZMod.natCast_zmod_val j).symm
      simp [hj]
    · have hj : j = (15 : ZMod 21) := by
        simpa [h15] using (ZMod.natCast_zmod_val j).symm
      simp [hj]
    · have hj : j = (18 : ZMod 21) := by
        simpa [h18] using (ZMod.natCast_zmod_val j).symm
      simp [hj]

lemma op_4147_partial_order_four_double_mem
    {K : Type*} [Field K] [CharP K 2]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 21) (j : ZMod 21)
    (hj : (ζ ^ j.val)^5 + ζ ^ j.val + 1 = 0) :
    (ζ ^ (2 * j).val)^5 + ζ ^ (2 * j).val + 1 = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  let x : K := ζ ^ j.val
  change x^5 + x + 1 = 0 at hj
  have hcast : ((2 * j).val : ZMod 21) = ((2 * j.val : ℕ) : ZMod 21) := by
    rw [ZMod.natCast_zmod_val]
    rw [← ZMod.natCast_zmod_val j]
    norm_num
  have hmod : (2 * j).val ≡ 2 * j.val [MOD 21] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hpow : ζ ^ (2 * j).val = x ^ 2 := by
    calc ζ ^ (2 * j).val = ζ ^ (2 * j.val) := by
          exact pow_eq_pow_of_modEq hmod hζ.pow_eq_one
      _ = ζ ^ (j.val * 2) := by rw [Nat.mul_comm]
      _ = (ζ ^ j.val)^2 := by rw [pow_mul]
      _ = x ^ 2 := by rfl
  rw [hpow]
  calc (x^2)^5 + x^2 + 1 = (x^5 + x + 1)^2 := by
        ring_nf; simp [h2]
    _ = 0 := by rw [hj]; ring

lemma op_4147_partial_order_four_root_cubic
    {K : Type*} [Field K] [CharP K 2]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 21) (j : ℕ)
    (hjcases : j = 3 ∨ j = 6 ∨ j = 9 ∨ j = 12 ∨ j = 15 ∨ j = 18)
    (hjroot : (ζ ^ j)^5 + ζ ^ j + 1 = 0) :
    (ζ ^ j)^3 + (ζ ^ j)^2 + 1 = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h11 : (1 : K) + 1 = 0 := by
    have htwo : (2 : K) = (1 : K) + 1 := by norm_num [Nat.cast_ofNat]
    rw [htwo] at h2; exact h2
  have hmul1 : ∀ (t : K), t + 1 = 0 → t = 1 := by
    intro t ht
    have hc := congrArg (fun u : K => u + 1) ht
    simpa [add_assoc, h11] using hc
  have hfac : ((ζ^j)^2 + ζ^j + 1) * ((ζ^j)^3 + (ζ^j)^2 + 1) = 0 := by
    rw [← hjroot]
    ring_nf; simp [h2]
  rcases mul_eq_zero.mp hfac with hq2 | hq3
  · exfalso
    have hx3 : (ζ^j)^3 = 1 := by
      have hid : ((ζ^j)^2 + ζ^j + 1) * (ζ^j + 1) = (ζ^j)^3 + 1 := by
        ring_nf; simp [h2]
      have hzero : (ζ^j)^3 + 1 = 0 := by rw [← hid, hq2, zero_mul]
      exact hmul1 _ hzero
    have hp : ζ ^ (3 * j) = 1 := by
      calc ζ ^ (3*j) = ζ ^ (j*3) := by rw [Nat.mul_comm]
        _ = (ζ^j)^3 := by rw [pow_mul]
        _ = 1 := hx3
    have hdiv : 21 ∣ 3 * j := (hζ.pow_eq_one_iff_dvd (3*j)).mp hp
    rcases hdiv with ⟨k, hk⟩
    omega
  · exact hq3

lemma op_4147_partial_order_four_not_both
    {K : Type*} [Field K] [CharP K 2]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 21)
    (h3 : (ζ ^ (3 : ZMod 21).val)^5 + ζ ^ (3 : ZMod 21).val + 1 = 0)
    (h18 : (ζ ^ (18 : ZMod 21).val)^5 + ζ ^ (18 : ZMod 21).val + 1 = 0) : False := by
  classical
  have zval : ∀ n : ℕ, n < 21 → ((n : ZMod 21).val = n) := by
    intro n hn
    exact ZMod.val_cast_of_lt hn
  have hdouble : ∀ j : ZMod 21,
      (ζ ^ j.val)^5 + ζ ^ j.val + 1 = 0 →
      (ζ ^ (2 * j).val)^5 + ζ ^ (2 * j).val + 1 = 0 := by
    intro j hj
    exact op_4147_partial_order_four_double_mem ζ hζ j hj
  have h6 : (ζ ^ (6 : ZMod 21).val)^5 + ζ ^ (6 : ZMod 21).val + 1 = 0 := by
    have := hdouble 3 h3
    norm_num at this ⊢
    exact this
  have h12 : (ζ ^ (12 : ZMod 21).val)^5 + ζ ^ (12 : ZMod 21).val + 1 = 0 := by
    have := hdouble 6 h6
    norm_num at this ⊢
    exact this
  have h15 : (ζ ^ (15 : ZMod 21).val)^5 + ζ ^ (15 : ZMod 21).val + 1 = 0 := by
    have := hdouble 18 h18
    norm_num at this ⊢
    exact this
  have h9 : (ζ ^ (9 : ZMod 21).val)^5 + ζ ^ (9 : ZMod 21).val + 1 = 0 := by
    have := hdouble 15 h15
    norm_num at this ⊢
    exact this
  have root3 : (ζ^3)^3 + (ζ^3)^2 + 1 = 0 := by
    apply op_4147_partial_order_four_root_cubic ζ hζ 3 (by simp)
    have hv : (3 : ZMod 21).val = 3 := zval 3 (by norm_num)
    simpa [hv] using h3
  have root6 : (ζ^6)^3 + (ζ^6)^2 + 1 = 0 := by
    apply op_4147_partial_order_four_root_cubic ζ hζ 6 (by simp)
    have hv : (6 : ZMod 21).val = 6 := zval 6 (by norm_num)
    simpa [hv] using h6
  have root9 : (ζ^9)^3 + (ζ^9)^2 + 1 = 0 := by
    apply op_4147_partial_order_four_root_cubic ζ hζ 9 (by simp)
    have hv : (9 : ZMod 21).val = 9 := zval 9 (by norm_num)
    simpa [hv] using h9
  have root12 : (ζ^12)^3 + (ζ^12)^2 + 1 = 0 := by
    apply op_4147_partial_order_four_root_cubic ζ hζ 12 (by simp)
    have hv : (12 : ZMod 21).val = 12 := zval 12 (by norm_num)
    simpa [hv] using h12
  have root15 : (ζ^15)^3 + (ζ^15)^2 + 1 = 0 := by
    apply op_4147_partial_order_four_root_cubic ζ hζ 15 (by simp)
    have hv : (15 : ZMod 21).val = 15 := zval 15 (by norm_num)
    simpa [hv] using h15
  have root18 : (ζ^18)^3 + (ζ^18)^2 + 1 = 0 := by
    apply op_4147_partial_order_four_root_cubic ζ hζ 18 (by simp)
    have hv : (18 : ZMod 21).val = 18 := zval 18 (by norm_num)
    simpa [hv] using h18
  let p : Polynomial K := Polynomial.X^3 + (Polynomial.X^2 + 1)
  have hp0 : p ≠ 0 := by
    intro hp
    have := congrArg (fun q : Polynomial K => Polynomial.eval 0 q) hp
    simp [p] at this
  have hpdeg : p.natDegree = 3 := by
    have hq : (Polynomial.X^2 + 1 : Polynomial K).natDegree < (Polynomial.X^3 : Polynomial K).natDegree := by
      have hle := Polynomial.natDegree_add_le (Polynomial.X^2 : Polynomial K) (1 : Polynomial K)
      simp at hle
      rw [Polynomial.natDegree_X_pow] at *
      omega
    have h := Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (p := (Polynomial.X^3 : Polynomial K)) (q := (Polynomial.X^2 + 1 : Polynomial K)) hq
    simpa [p] using h
  let Z : Finset K := {ζ^3, ζ^6, ζ^9, ζ^12, ζ^15, ζ^18}
  have hZcard : Z.card = 6 := by
    have hpow_ne : ∀ (a b : ℕ), a < 21 → b < 21 → a ≠ b → ζ ^ a ≠ ζ ^ b := by
      intro a b ha hb hab heq
      exact hab (hζ.pow_inj ha hb heq)
    simp [Z, hpow_ne]
  have hZsub : Z.val ⊆ p.roots := by
    intro x hx
    simp [Z] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Polynomial.mem_roots hp0]; simpa [p, add_assoc] using root3
    · rw [Polynomial.mem_roots hp0]; simpa [p, add_assoc] using root6
    · rw [Polynomial.mem_roots hp0]; simpa [p, add_assoc] using root9
    · rw [Polynomial.mem_roots hp0]; simpa [p, add_assoc] using root12
    · rw [Polynomial.mem_roots hp0]; simpa [p, add_assoc] using root15
    · rw [Polynomial.mem_roots hp0]; simpa [p, add_assoc] using root18
  have hle : Z.card ≤ p.natDegree := Polynomial.card_le_degree_of_subset_roots hZsub
  simp [hZcard, hpdeg] at hle

open Classical in
/-- OP-4147 special case q = 4: packing two disjoint Singer difference sets with dilation 5 in characteristic 2. -/
theorem op_4147_partial_order_four
    {K : Type*} [Field K] [CharP K 2]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 21) :
    let D : Finset (ZMod 21) :=
      Finset.filter (fun j : ZMod 21 => (ζ ^ j.val) ^ 5 + ζ ^ j.val + 1 = 0) Finset.univ
    let a : ZMod 21 := (5 : ZMod 21)
    ∃ s : Fin 2 → ZMod 21,
      s 0 = 0 ∧
      Pairwise (fun i j => Disjoint (Finset.image (fun x => s i + a ^ (i : ℕ) * x) D)
                                   (Finset.image (fun x => s j + a ^ (j : ℕ) * x) D)) := by
  classical
  dsimp only
  let D : Finset (ZMod 21) :=
      Finset.filter (fun j : ZMod 21 => (ζ ^ j.val) ^ 5 + ζ ^ j.val + 1 = 0) Finset.univ
  change ∃ s : Fin 2 → ZMod 21, s 0 = 0 ∧
    Pairwise (fun i j => Disjoint (Finset.image (fun x => s i + (5 : ZMod 21) ^ (i : ℕ) * x) D)
                                 (Finset.image (fun x => s j + (5 : ZMod 21) ^ (j : ℕ) * x) D))
  have hmemD : ∀ j : ZMod 21,
      j ∈ D ↔ (ζ ^ j.val)^5 + ζ ^ j.val + 1 = 0 := by
    intro j
    simp [D]
  let All : Finset (ZMod 21) := {7, 14, 3, 6, 9, 12, 15, 18}
  let A : Finset (ZMod 21) := {7, 14, 3, 6, 12}
  let B : Finset (ZMod 21) := {7, 14, 9, 15, 18}
  have hclass : ∀ j : ZMod 21, j ∈ D → j ∈ All := by
    intro j hj
    rw [hmemD] at hj
    have := op_4147_partial_order_four_D_mem_class ζ hζ j hj
    simpa [All] using this
  have hdoubleD : ∀ j : ZMod 21, j ∈ D → (2 * j) ∈ D := by
    intro j hj
    rw [hmemD] at hj ⊢
    exact op_4147_partial_order_four_double_mem ζ hζ j hj
  have hnoD : ¬ ((3 : ZMod 21) ∈ D ∧ (18 : ZMod 21) ∈ D) := by
    rintro ⟨h3, h18⟩
    rw [hmemD] at h3 h18
    exact op_4147_partial_order_four_not_both ζ hζ h3 h18
  have ruleA : ∀ j : ZMod 21, j ∈ All → j ≠ 9 → j ≠ 15 → j ≠ 18 → j ∈ A := by
    decide
  have ruleB : ∀ j : ZMod 21, j ∈ All → j ≠ 3 → j ≠ 6 → j ≠ 12 → j ∈ B := by
    decide
  by_cases h3 : (3 : ZMod 21) ∈ D
  · have hnot18 : (18 : ZMod 21) ∉ D := fun h18 => hnoD ⟨h3, h18⟩
    have hnot9 : (9 : ZMod 21) ∉ D := by
      intro h9
      have h18mem : (18 : ZMod 21) ∈ D := by
        have := hdoubleD 9 h9
        norm_num at this
        exact this
      exact hnot18 h18mem
    have hnot15 : (15 : ZMod 21) ∉ D := by
      intro h15
      have h9mem : (9 : ZMod 21) ∈ D := by
        have := hdoubleD 15 h15
        norm_num at this
        exact this
      exact hnot9 h9mem
    have hDsub : D ⊆ A := by
      intro j hj
      have hc := hclass j hj
      have hn9 : j ≠ 9 := by
        intro hj9
        apply hnot9
        simpa [hj9] using hj
      have hn15 : j ≠ 15 := by
        intro hj15
        apply hnot15
        simpa [hj15] using hj
      have hn18 : j ≠ 18 := by
        intro hj18
        apply hnot18
        simpa [hj18] using hj
      exact ruleA j hc hn9 hn15 hn18
    have hdisjA : Disjoint A (Finset.image (fun x : ZMod 21 => (1 : ZMod 21) + 5 * x) A) := by
      decide
    have himg : Finset.image (fun x : ZMod 21 => (1 : ZMod 21) + 5 * x) D ⊆
        Finset.image (fun x : ZMod 21 => (1 : ZMod 21) + 5 * x) A :=
      Finset.image_mono _ hDsub
    have hdisjD : Disjoint D (Finset.image (fun x : ZMod 21 => (1 : ZMod 21) + 5 * x) D) :=
      Disjoint.mono hDsub himg hdisjA
    let s : Fin 2 → ZMod 21 := fun i => if i = 0 then 0 else 1
    refine ⟨s, by simp [s], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · simpa [s] using hdisjD
    · simpa [s] using Disjoint.symm hdisjD
    · simp at hij
  · have hnot12 : (12 : ZMod 21) ∉ D := by
      intro h12
      apply h3
      have := hdoubleD 12 h12
      norm_num at this
      exact this
    have hnot6 : (6 : ZMod 21) ∉ D := by
      intro h6
      apply hnot12
      have := hdoubleD 6 h6
      norm_num at this
      exact this
    have hDsub : D ⊆ B := by
      intro j hj
      have hc := hclass j hj
      have hn3 : j ≠ 3 := by
        intro hj3
        apply h3
        simpa [hj3] using hj
      have hn6 : j ≠ 6 := by
        intro hj6
        apply hnot6
        simpa [hj6] using hj
      have hn12 : j ≠ 12 := by
        intro hj12
        apply hnot12
        simpa [hj12] using hj
      exact ruleB j hc hn3 hn6 hn12
    have hdisjB : Disjoint B (Finset.image (fun x : ZMod 21 => (5 : ZMod 21) + 5 * x) B) := by
      decide
    have himg : Finset.image (fun x : ZMod 21 => (5 : ZMod 21) + 5 * x) D ⊆
        Finset.image (fun x : ZMod 21 => (5 : ZMod 21) + 5 * x) B :=
      Finset.image_mono _ hDsub
    have hdisjD : Disjoint D (Finset.image (fun x : ZMod 21 => (5 : ZMod 21) + 5 * x) D) :=
      Disjoint.mono hDsub himg hdisjB
    let s : Fin 2 → ZMod 21 := fun i => if i = 0 then 0 else 5
    refine ⟨s, by simp [s], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · simpa [s] using hdisjD
    · simpa [s] using Disjoint.symm hdisjD
    · simp at hij
