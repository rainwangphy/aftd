import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricStationaryColumn

/-!
# hypermetric_stationary_coordinates_test

Topic: combinatorics   Node: a71681791e49

Provenance: helper lemma. OP-4383, a sufficient condition for hypermetric_stationary_coordinates. Together with hypermetric_barycentric_bound this controls a subset of the full-rank stationary configurations in the unit case of arXiv:2612.38194.

For each positive integer s take real arrays A on Fin (s+1) squared, B on Fin s squared and X,L on Fin (s+1) × Fin s. Assume A symmetric with zero diagonal and strictly positive off-diagonals, strictly negative quadratic form on all nonzero zero-sum vectors. B is symmetric and strictly positive entrywise, and X is strictly positive entrywise. Suppose the columns of L sum to 1, A L=X, ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ, Aᵢₖ ∑ⱼ Lₖⱼ/Xᵢⱼ=1 for i≠k, and (∑ᵢ XᵢⱼLᵢₗ)/Bⱼₗ equals 2 for j=l and 1 otherwise. Also assume C defined entrywise by Cⱼₗ=1/Bⱼₗ is positive semidefinite, and for each j there is a vector y with Cy=eⱼ and s yⱼ≥2(s−1) Bⱼⱼ. Then L is entrywise nonnegative.
-/

open Matrix Finset in
theorem hypermetric_stationary_coordinates_test
    (s : ℕ) (hs : 1 ≤ s)
    (A : Fin (s+1) → Fin (s+1) → ℝ)
    (B : Fin s → Fin s → ℝ)
    (X L : Fin (s+1) → Fin s → ℝ)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i) (bsym : ∀ j l, B j l = B l j)
    (neg : ∀ v : Fin (s+1) → ℝ, v ≠ 0 → (∑ i, v i) = 0 →
      (∑ i, ∑ k, v i * v k * A i k) < 0)
    (mass : ∀ j, ∑ i, L i j = 1)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (dual : ∀ i j, ∑ l, L i l / B j l = 1 / X i j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1)
    (q : ∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1)
    (ps : (Matrix.of fun j l => (B j l)⁻¹).PosSemidef)
    (test : ∀ j, ∃ y : Fin s → ℝ, (∀ k, (∑ l, y l / B k l) = if k = j then 1 else 0) ∧
      ((s:ℝ)-1) * (2 * B j j) ≤ s * y j) :
    ∀ i j, 0 ≤ L i j := by
  let D : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := of A
  let C : Matrix (Fin s) (Fin s) ℝ := of fun j l => (B j l)⁻¹
  let M : Matrix (Fin (s+1)) (Fin s) ℝ := of L
  have d : Dᵀ = D := by ext i k; exact asym k i
  have c : Cᵀ = C := by ext j l; exact congrArg Inv.inv (bsym l j)
  have n (u : Fin (s+1) → ℝ) (hu : (∑ i, u i) = 0) : u ⬝ᵥ D *ᵥ u ≤ 0 := by
    by_cases e : u = 0
    · simp [e]
    · simpa only [D, mulVec, dotProduct, of_apply, mul_sum, mul_assoc, mul_comm, mul_left_comm]
        using (neg u e hu).le
  have x (i j) : D i ⬝ᵥ Mᵀ j = X i j := mix i j
  have f (i j) : M i ⬝ᵥ C j = 1 / X i j := by
    simpa only [C, M, dotProduct,of_apply,div_eq_mul_inv] using dual i j
  have div (j l) : Mᵀ j ⬝ᵥ D *ᵥ Mᵀ l =
      (if j = l then 2 else 1) * B j l := by
    rw [dotProduct_comm]
    have v : (∑ i, X i l * L i j) = (if l = j then 2 else 1) * B l j :=
      (div_eq_iff (hb l j).ne').mp (q l j)
    calc
      _ = ∑ i, X i l * L i j := sum_congr rfl fun i _ => congrArg (· * L i j) (x i l)
      _ = _ := by rw [v,bsym l j]; simp only [eq_comm (a:=l) (b:=j)]
  have pu (i k) : D i k * (M i ⬝ᵥ C *ᵥ M k) = 1 - if i = k then 1 else 0 := by
    by_cases ne : i = k
    · simp [D,ne,aa]
    rw [if_neg ne,sub_zero,dotProduct_mulVec,← mulVec_transpose,c]
    have v (j) : (C *ᵥ M i) j * M k j = L k j / X i j := by
      change (C j ⬝ᵥ M i) * L k j = _
      rw [dotProduct_comm,f]
      ring
    change A i k * (∑ j, (C *ᵥ M i) j * M k j) = 1
    simp_rw [v]
    exact p i k ne
  have pv (j l) : (Mᵀ j ⬝ᵥ D *ᵥ Mᵀ l) * C j l = 1 + if j = l then 1 else 0 := by
    rw [div]
    change ((if j = l then 2 else 1) * B j l) * (B j l)⁻¹ = _
    rw [mul_assoc, mul_inv_cancel₀ (hb j l).ne']
    split <;> norm_num
  have pr (i j) : (D i ⬝ᵥ Mᵀ j) * (M i ⬝ᵥ C j) = 1 := by
    rw [x,f,one_div,mul_inv_cancel₀ (hx _ _).ne']
  intro i j
  obtain ⟨y,hy,large⟩ := test j
  have cy : C *ᵥ y = Pi.single j 1 := by
    ext k
    rw [Pi.single_apply,← hy]
    simp only [C,mulVec,dotProduct,of_apply,div_eq_mul_inv,mul_comm]
  have diag : Mᵀ j ⬝ᵥ D *ᵥ Mᵀ j = 2 * B j j := by rw [div,if_pos rfl]
  exact hypermetric_stationary_column D C M d n ps mass pu pv pr s (Fintype.card_fin _)
    j y cy (fun k => by rw [x]; exact hx _ _) (by rw [diag]; exact mul_pos (by norm_num) (hb _ _))
    (by rw [diag]; exact large) i
