import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricNegativeMode
import AFTD.Kb.Tcs.HypermetricStationaryTensor
import AFTD.Kb.Tcs.HypermetricStationaryRowExact
import AFTD.Kb.Tcs.HypermetricFrameReciprocal

/-!
# hypermetric_stationary_quadratic_reduction

Topic: combinatorics   Node: aa8e38549823

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Investigation of the sign criterion for full-rank stationary configurations. The new quadratic test is not asserted in the source.

Let s be a positive integer. Take real arrays A on Fin (s+1) squared, B on Fin s squared, X and L on Fin (s+1) × Fin s. Suppose A is symmetric with zero diagonal and positive off-diagonals, strictly negative as a quadratic form on nonzero zero-sum vectors, B is symmetric and strictly positive entrywise, and X is strictly positive entrywise. Assume the columns of L sum to 1, AL=X, ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ, Aᵢₖ∑ⱼ Lₖⱼ/Xᵢⱼ=1 for i≠k, and (XᵀL)ⱼₗ/Bⱼₗ=1+δⱼₗ. Suppose also the following test holds. For every i and real vector z indexed by Fin s, put wⱼ=∑ₗ Xᵢₗ Lᵢₗ zₗ/Bⱼₗ. Then ∑ₖ Aᵢₖ² (Lz)ₖ (Lw)ₖ ≤ ∑ⱼ Xᵢⱼ² zⱼ wⱼ. Under these assumptions L is entrywise nonnegative.
-/

open Matrix Finset in
theorem hypermetric_stationary_quadratic_reduction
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

    (test : ∀ i (z : Fin s → ℝ),
      let w := fun j => ∑ l, X i l * L i l * z l / B j l
      (∑ k, A i k ^ 2 * (∑ l, L k l * z l) * (∑ l, L k l * w l)) ≤
        ∑ j, X i j ^ 2 * z j * w j) :
    ∀ i j, 0 ≤ L i j := by
  let D : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := of A
  let C : Matrix (Fin s) (Fin s) ℝ := of fun j l => (B j l)⁻¹
  let M : Matrix (Fin (s+1)) (Fin s) ℝ := of L
  have d : Dᵀ = D := by ext i k; exact asym k i
  have c : Cᵀ = C := by ext j l; exact congrArg Inv.inv (bsym l j)
  have n (u : Fin (s+1) → ℝ) (hu : (∑ i, u i) = 0) (e : u ≠ 0) : u ⬝ᵥ D *ᵥ u < 0 := by
    simpa only [D, mulVec, dotProduct, of_apply, mul_sum, mul_assoc, mul_comm, mul_left_comm]
      using neg u e hu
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
  let G := Matrix.of fun j l => ((if j = l then 2 else 1) : ℝ) * B j l
  have cpos : C.PosDef := by
    have pd := hypermetric_frame_reciprocal D M d (0 : Fin (s+1)) (aa 0)
      (fun u hu => by
        by_cases z : u = 0
        · simp [z]
        exact (n u hu z).le) mass G div (by
          intro j l
          simp only [G, Matrix.of_apply]
          split
          · exact mul_pos (by norm_num) (hb _ _)
          · exact mul_pos (by norm_num) (hb _ _))
    convert pd using 1
    ext j l
    change (B j l)⁻¹ = (if j = l then (2:ℝ) else 1) * (((if j = l then 2 else 1) : ℝ) * B j l)⁻¹
    split <;> field_simp [(hb j l).ne']

  intro i j
  by_contra! bad
  let b := fun l => X i l * L i l
  obtain ⟨y,t,ht,ny,ey⟩ := hypermetric_negative_mode C cpos b j
    (mul_neg_of_pos_of_neg (hx i j) bad)
  let z := C *ᵥ y
  let w := fun k => ∑ l, X i l * L i l * z l / B k l
  have ew (k) : w k = t * z k := by
    change _ = t * ∑ l, C k l * y l
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    change b l * (C *ᵥ y) l / B k l = t * ((B k l)⁻¹ * y l)
    rw [ey]
    ring
  have kw (k) : (∑ l, L k l * w l) = t * (∑ l, L k l * z l) := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ew]
    ring
  let left := ∑ k, (A i k * (M k ⬝ᵥ C *ᵥ y))^2
  let right := ∑ l, (X i l * z l)^2
  have rev : right ≤ left := by
    apply le_of_mul_le_mul_left _ (neg_pos.mpr ht)
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    unfold left right
    rw [mul_sum,mul_sum]
    calc
      _ = ∑ k, A i k ^ 2 * (∑ l, L k l * z l) * (∑ l, L k l * w l) := by
        refine sum_congr rfl fun k _ => ?_
        rw [kw]
        change t * (A i k * (∑ l, L k l * z l))^2 = _
        ring
      _ ≤ _ := test i z
      _ = _ := by
        refine sum_congr rfl fun l _ => ?_
        change X i l ^ 2 * z l * w l = _
        rw [ew]
        ring
  have nn (v : Fin (s+1) → ℝ) (hv : ∑ i, v i = 0) : v ⬝ᵥ D *ᵥ v ≤ 0 := by
    by_cases e : v = 0
    · simp [e]
    exact (n v hv e).le
  have val (l) : Mᵀ l ⬝ᵥ D *ᵥ Pi.single i 1 = X i l := by
    rw [dotProduct_mulVec,← mulVec_transpose,d,dotProduct_single,mul_one]
    exact x i l
  have le : left ≤ right := by
    have t0 := hypermetric_stationary_tensor D C M d nn cpos.posSemidef mass pu pv pr
      (Pi.single i 1) y
    have z0 : (Pi.single i 1) ⬝ᵥ D *ᵥ (Pi.single i 1) = 0 := by
      rw [single_dotProduct,one_mul]
      change D i ⬝ᵥ (Pi.single i 1) = 0
      rw [dotProduct_single,mul_one]
      exact aa i
    have va (k) : D k ⬝ᵥ (Pi.single i 1) = A i k := by
      rw [dotProduct_single,mul_one]
      exact asym k i
    simp only [z0,zero_mul,zero_add,val,va] at t0
    exact t0
  have e := hypermetric_stationary_row_exact D C M d n cpos mass pu pv pr i (aa i) y (by
    simp_rw [x]
    exact le.antisymm rev)
  apply ny
  ext l
  have f1 : y l = t * y l := by
    calc
      y l = X i l * z l * L i l := by have el := e l; rw [x] at el; exact el
      _ = b l * (C *ᵥ y) l := by change X i l * z l * L i l = X i l * L i l * z l; ring
      _ = t * y l := ey l
  exact (mul_eq_zero.mp (show (1-t)*y l = 0 by linarith only [f1])).resolve_left (by linarith)
