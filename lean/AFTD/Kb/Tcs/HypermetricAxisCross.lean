import AFTD.Prelude

/-!
# hypermetric_axis_cross

Topic: combinatorics   Node: 9117bd4c740f

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Helper for the axial route to hypermetric_stationary_coordinates and the test of the inverse sign condition.

Suppose A is real symmetric with zero diagonal, columns of L sum to one, ∑ₖ aₖLₖⱼ=tⱼ, ∑ₖ AᵢₖLₖⱼ=1−aᵢtⱼ and Aᵢₖ∑ⱼ Lₖⱼ/(1−aᵢtⱼ)=1 off diagonal. Let t have at least two distinct values and a have at most two. Then ∑ⱼ Lₖⱼ/(1−aᵢtⱼ)=1/(1−aᵢaₖ) whenever aᵢ≠aₖ.
-/

open Finset in
theorem hypermetric_axis_cross_linear_zero (c d : ℝ) (s v : ℝ) (hsv : s ≠ v)
    (h1 : c + d * s = 0) (h2 : c + d * v = 0) (x : ℝ) :
    c + d * x = 0 := by
  have hd : d = 0 := by
    have : d * (s - v) = 0 := by
      calc d * (s - v) = (c + d * s) - (c + d * v) := by ring
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := by ring
    cases mul_eq_zero.mp this with
    | inl h => exact h
    | inr h => exact False.elim (hsv (sub_eq_zero.mp h))
  have hc : c = 0 := by
    calc c = (c + d * s) - d * s := by ring
    _ = 0 - 0 * s := by rw [h1, hd]
    _ = 0 := by ring
  rw [hc, hd]
  ring

open Finset in
theorem hypermetric_axis_cross_row_eq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : I → I → ℝ) (a : I → ℝ) (t : J → ℝ) (L : I → J → ℝ)
    (mix : ∀ i j, ∑ k, A i k * L k j = 1-a i*t j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j/(1-a i*t j)) = 1)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i)
    (k1 k2 : I) (hk : a k1 = a k2) (j : J) :
    L k1 j = L k2 j := by
  by_cases h_ne : k1 = k2
  · rw [h_ne]
  · have c_ne : A k1 k2 ≠ 0 := by
      intro hz
      have := p k1 k2 h_ne
      rw [hz, zero_mul] at this
      exact zero_ne_one this
    have h_diff : ∑ m, (A k1 m - A k2 m) * L m j = 0 := by
      have h1 := mix k1 j
      have h2 := mix k2 j
      rw [hk] at h1
      have : (∑ m, A k1 m * L m j) - (∑ m, A k2 m * L m j) = 0 := by rw [h1, h2, sub_self]
      rw [← sum_sub_distrib] at this
      have : (∑ m, (A k1 m * L m j - A k2 m * L m j)) = ∑ m, (A k1 m - A k2 m) * L m j := by
        apply sum_congr rfl; intro m _; ring
      linarith
    have h_term : ∀ m, (A k1 m - A k2 m) * L m j =
        if m = k1 then - A k1 k2 * L k1 j
        else if m = k2 then A k1 k2 * L k2 j
        else 0 := by
      intro m
      rcases eq_or_ne m k1 with hm1 | hm1
      · rw [if_pos hm1, hm1, aa k1, zero_sub, asym k2 k1]
      · rcases eq_or_ne m k2 with hm2 | hm2
        · rw [if_neg hm1, if_pos hm2, hm2, aa k2, sub_zero]
        · rw [if_neg hm1, if_neg hm2]
          have ne1 : k1 ≠ m := Ne.symm hm1
          have ne2 : k2 ≠ m := Ne.symm hm2
          have p1 := p k1 m ne1
          have p2 := p k2 m ne2
          rw [hk] at p1
          have S_ne : (∑ j_1, L m j_1 / (1 - a k2 * t j_1)) ≠ 0 := by
            intro hz; rw [hz, mul_zero] at p1; exact zero_ne_one p1
          have eq_A : A k1 m = A k2 m := mul_right_cancel₀ S_ne (by rw [p1, p2])
          rw [eq_A, sub_self, zero_mul]
    have h_sum : ∑ m, (A k1 m - A k2 m) * L m j = - A k1 k2 * L k1 j + A k1 k2 * L k2 j := by
      rw [sum_congr rfl (fun m _ => h_term m)]
      have h_split : (fun m => if m = k1 then - A k1 k2 * L k1 j else if m = k2 then A k1 k2 * L k2 j else 0) =
                     (fun m => (if m = k1 then - A k1 k2 * L k1 j else 0) +
                               (if m = k2 then A k1 k2 * L k2 j else 0)) := by
        ext m
        by_cases hm1 : m = k1
        · subst hm1; simp [h_ne]
        · simp [hm1]
      rw [h_split, sum_add_distrib, sum_ite_eq' univ k1, sum_ite_eq' univ k2]
      simp
    have h_lin : A k1 k2 * (L k2 j - L k1 j) = 0 := by
      calc A k1 k2 * (L k2 j - L k1 j) = - A k1 k2 * L k1 j + A k1 k2 * L k2 j := by ring
      _ = ∑ m, (A k1 m - A k2 m) * L m j := h_sum.symm
      _ = 0 := h_diff
    cases mul_eq_zero.mp h_lin with
    | inl h => exact False.elim (c_ne h)
    | inr h => exact sub_eq_zero.mp h |>.symm

open Finset in
theorem hypermetric_axis_cross_A_eq {I J : Type*} [Fintype I] [Fintype J]
    (A : I → I → ℝ) (a : I → ℝ) (t : J → ℝ) (L : I → J → ℝ)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j/(1-a i*t j)) = 1)
    (asym : ∀ i k, A i k = A k i)
    (i k : I) (ne : a i ≠ a k) (h : I) (ha : a h = a k) :
    A i h = A i k := by
  have hi_h : h ≠ i := fun eq => ne (by subst eq; exact ha)
  have hi_k : k ≠ i := fun eq => ne (by subst eq; rfl)
  have ph := p h i hi_h
  have pk := p k i hi_k
  rw [ha] at ph
  have h_eq : A h i * (∑ j, L i j / (1 - a k * t j)) = A k i * (∑ j, L i j / (1 - a k * t j)) := by
    rw [ph, pk]
  have h_sum_ne : (∑ j, L i j / (1 - a k * t j)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at pk
    exact zero_ne_one pk
  have h_A_eq : A h i = A k i := mul_right_cancel₀ h_sum_ne h_eq
  rw [asym i h, asym i k, h_A_eq]

open Finset in
theorem hypermetric_axis_cross {I J : Type*} [Fintype I] [Fintype J]
    (A : I → I → ℝ) (a : I → ℝ) (t : J → ℝ) (L : I → J → ℝ)
    (mass : ∀ j, ∑ i, L i j = 1)
    (cent : ∀ j, ∑ i, a i * L i j = t j)
    (mix : ∀ i j, ∑ k, A i k * L k j = 1-a i*t j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j/(1-a i*t j)) = 1)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i)
    (s v : J) (sv : t s ≠ t v)
    (levels : ∀ i k, a i ≠ a k → ∀ h, a h = a i ∨ a h = a k) :
    ∀ i k, a i ≠ a k → ∑ j, L k j / (1-a i*t j) = 1/(1-a i*a k) := by
  intro i k ne
  classical
  let I1 := univ.filter fun m => a m = a i
  let I2 := univ.filter fun m => a m = a k
  let N1 : ℝ := I1.card
  let E := ∑ m ∈ I1, A i m
  have h_disj : Disjoint I1 I2 := by
    rw [disjoint_filter]
    intro x _ hx1 hx2
    exact ne (hx1.symm.trans hx2)
  have h_union : I1 ∪ I2 = univ := by
    ext x
    simp [I1, I2, levels i k ne x]
  have h_split : ∀ f : I → ℝ, (∑ m, f m) = (∑ m ∈ I1, f m) + (∑ m ∈ I2, f m) := by
    intro f
    conv_lhs => rw [← h_union]
    exact sum_union h_disj
  let u1 : J → ℝ := fun j => ∑ m ∈ I1, L m j
  let u2 : J → ℝ := fun j => ∑ m ∈ I2, L m j
  have h_mass : ∀ j, u1 j + u2 j = 1 := fun j => by
    rw [← h_split (fun m => L m j), mass]
  have h_cent : ∀ j, a i * u1 j + a k * u2 j = t j := by
    intro j
    have : (∑ m, a m * L m j) = (∑ m ∈ I1, a i * L m j) + (∑ m ∈ I2, a k * L m j) := by
      rw [h_split (fun m => a m * L m j)]
      congr 1
      · apply sum_congr rfl; intro m hm; rw [mem_filter.mp hm |>.2]
      · apply sum_congr rfl; intro m hm; rw [mem_filter.mp hm |>.2]
    rw [cent j] at this
    dsimp [u1, u2]
    rw [mul_sum, mul_sum]
    exact this.symm
  have h_u1 : ∀ j, (a k - a i) * u1 j = a k - t j := by
    intro j
    calc (a k - a i) * u1 j = a k * (u1 j + u2 j) - (a i * u1 j + a k * u2 j) := by ring
    _ = a k * 1 - t j := by rw [h_mass j, h_cent j]
    _ = a k - t j := by ring
  have h_u2 : ∀ j, (a k - a i) * u2 j = t j - a i := by
    intro j
    calc (a k - a i) * u2 j = (a i * u1 j + a k * u2 j) - a i * (u1 j + u2 j) := by ring
    _ = t j - a i * 1 := by rw [h_mass j, h_cent j]
    _ = t j - a i := by ring
  have h_row : ∀ m ∈ I1, ∀ j, L m j = L i j := by
    intro m hm j
    have hm_a : a m = a i := mem_filter.mp hm |>.2
    exact hypermetric_axis_cross_row_eq A a t L mix p aa asym m i hm_a j
  have h_u1_eq : ∀ j, u1 j = N1 * L i j := by
    intro j
    dsimp [u1, N1]
    have : (∑ m ∈ I1, L m j) = ∑ m ∈ I1, L i j :=
      sum_congr rfl (fun m hm => h_row m hm j)
    rw [this, sum_const, nsmul_eq_mul]
  have h_A_eq : ∀ m ∈ I2, A i m = A i k := by
    intro m hm
    have hm_a : a m = a k := mem_filter.mp hm |>.2
    exact hypermetric_axis_cross_A_eq A a t L p asym i k ne m hm_a
  have h_mix_split : ∀ j, 1 - a i * t j = E * L i j + A i k * u2 j := by
    intro j
    have hm := mix i j
    rw [h_split (fun m => A i m * L m j)] at hm
    have hI1 : (∑ m ∈ I1, A i m * L m j) = E * L i j := by
      have : (∑ m ∈ I1, A i m * L m j) = ∑ m ∈ I1, A i m * L i j :=
        sum_congr rfl (fun m hm => by rw [h_row m hm j])
      rw [this, ← sum_mul]
    have hI2 : (∑ m ∈ I2, A i m * L m j) = A i k * u2 j := by
      have : (∑ m ∈ I2, A i m * L m j) = ∑ m ∈ I2, A i k * L m j :=
        sum_congr rfl (fun m hm => by rw [h_A_eq m hm])
      rw [this, ← mul_sum]
    rw [hI1, hI2] at hm
    exact hm.symm
  let c := E * a k - N1 * A i k * a i - N1 * (a k - a i)
  let d := -E + N1 * A i k + N1 * (a k - a i) * a i
  have h_cd : ∀ j, c + d * t j = 0 := by
    intro j
    have H : E * (a k - t j) + N1 * A i k * (t j - a i) - N1 * (a k - a i) * (1 - a i * t j) = 0 := by
      have h1 := h_u1 j
      have h2 := h_u2 j
      have hm := h_mix_split j
      rw [h_u1_eq j] at h1
      have h1' : a k - t j = (a k - a i) * (N1 * L i j) := h1.symm
      have h2' : t j - a i = (a k - a i) * u2 j := h2.symm
      calc E * (a k - t j) + N1 * A i k * (t j - a i) - N1 * (a k - a i) * (1 - a i * t j)
        _ = E * ((a k - a i) * (N1 * L i j)) + N1 * A i k * ((a k - a i) * u2 j) -
            N1 * (a k - a i) * (E * L i j + A i k * u2 j) := by rw [h1', h2', hm]
        _ = 0 := by ring
    calc c + d * t j
      _ = E * (a k - t j) + N1 * A i k * (t j - a i) - N1 * (a k - a i) * (1 - a i * t j) := by
        dsimp [c, d]; ring
      _ = 0 := H
  have h_zero := hypermetric_axis_cross_linear_zero c d (t s) (t v) sv (h_cd s) (h_cd v) (a k)
  have h_eval : c + d * a k = N1 * (a k - a i) * (A i k - (1 - a i * a k)) := by
    dsimp [c, d]; ring
  rw [h_eval] at h_zero
  have hN1 : N1 ≠ 0 := by
    have hi : i ∈ I1 := by simp [I1]
    have h_card : 1 ≤ I1.card := card_le_card (singleton_subset_iff.mpr hi) |>.trans_eq' (by simp)
    exact Nat.cast_ne_zero.mpr (by omega)
  have h_sub_ne : a k - a i ≠ 0 := sub_ne_zero.mpr (ne.symm)
  have h_prod : N1 * (a k - a i) ≠ 0 := mul_ne_zero hN1 h_sub_ne
  have h_Aik_eq : A i k = 1 - a i * a k := by
    have h_diff : A i k - (1 - a i * a k) = 0 :=
      mul_eq_zero.mp h_zero |>.resolve_left h_prod
    exact sub_eq_zero.mp h_diff
  have hi_k : i ≠ k := fun eq => ne (by subst eq; rfl)
  have hp := p i k hi_k
  rw [h_Aik_eq] at hp
  exact eq_one_div_of_mul_eq_one_right hp
