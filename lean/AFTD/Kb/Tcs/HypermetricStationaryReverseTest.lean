import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricReverseContraction
import AFTD.Kb.Tcs.HypermetricStationaryRowExact

/-!
# hypermetric_stationary_reverse_test

Topic: combinatorics   Node: 4dc687eb4ac5

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

Assume the stationary coordinate hypotheses, positive definiteness of the entrywise reciprocal C of B, and for every i,j,l with exactly one of Lᵢⱼ,Lᵢₗ strictly positive assume Xᵢⱼ²/Bⱼₗ ≤ ∑ₖ Aᵢₖ²Lₖⱼ/Xₖₗ. Then all entries of L are nonnegative.
-/

open Matrix Finset in
theorem hypermetric_stationary_reverse_test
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
    (ps : (Matrix.of fun j l => (B j l)⁻¹).PosDef)
    (test : ∀ i j l, ¬ (0 < L i j ↔ 0 < L i l) →
      X i j ^ 2 / B j l ≤ ∑ k, A i k ^ 2 * L k j / X k l) :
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
  intro i j
  let F := fun k l => 1 / X k l
  let y := fun l => max (L i l) 0
  have ff (k l) : ∑ b, L k b * C b l = F k l := by
    change M k ⬝ᵥ Cᵀ l = _
    rw [c,f]
  have cu (b) : X i b * (∑ l, C b l * L i l) = 1 := by
    change X i b * (C b ⬝ᵥ M i) = _
    rw [dotProduct_comm,← x]
    exact pr i b
  have au (k) : A i k ^ 2 * (∑ l, F k l * L i l) = A i k := by
    by_cases g : i = k
    · subst k; simp [aa]
    have e : (∑ l, F k l * L i l) = ∑ l, L i l / X k l := by
      exact sum_congr rfl fun l _ => by unfold F; ring
    rw [e,sq,mul_assoc,asym i k,p k i (Ne.symm g),mul_one]
  have ax (k) : A i k ^ 2 * (∑ l, L k l * (X i l)⁻¹) = A i k := by
    by_cases g : i = k
    · subst k; simp [aa]
    rw [sq,mul_assoc]
    simp_rw [← div_eq_mul_inv]
    rw [p i k g,mul_one]
  have eq := hypermetric_reverse_contraction C L F (A i) (X i) (L i)
    (hx i) (mix i) ff cu au ax (fun b l h => by
      simpa only [C,Matrix.of_apply,F,div_eq_mul_inv,one_mul] using test i b l h)
  have fy (k) : M k ⬝ᵥ C *ᵥ y = ∑ l, F k l * y l := by
    rw [dotProduct_mulVec,← mulVec_transpose,c]
    refine sum_congr rfl fun l _ => ?_
    change (C l ⬝ᵥ M k) * y l = _
    rw [dotProduct_comm,f]
  have e := hypermetric_stationary_row_exact D C M d n ps mass pu pv pr i (aa i) y
    (by simp only [fy,x]; exact eq) j
  rw [x] at e
  change y j = X i j * (C j ⬝ᵥ y) * L i j at e
  have low : 0 < C j ⬝ᵥ y := by
    have lo : 0 < C j ⬝ᵥ M i := by
      rw [dotProduct_comm,f]
      exact one_div_pos.mpr (hx i j)
    refine lo.trans_le (sum_le_sum fun l _ => ?_)
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr (hb j l).le)
  exact nonneg_of_mul_nonneg_right (show 0 ≤ X i j * (C j ⬝ᵥ y) * L i j by rw [← e]; exact le_max_right _ _)
    (mul_pos (hx i j) low)
