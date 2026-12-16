import AFTD.Prelude

/-!
# op_3688_slicing_dimension_six_le_five

Topic: combinatorics   Node: d2d7a8cf6c31

Provenance: formalization of a published result. Source: arXiv:2612.20555 Sec. 1, paragraph 2

In dimension 6, the minimum number of affine hyperplanes strictly slicing every edge of the hypercube {-1, 1}⁶ is at most 5.
-/

open scoped BigOperators

def op_3688_slicing_dimension_six_le_five_p6 : Fin 5 → Fin 6 → ℤ
  | 0 => ![1, 1, 1, 3, 3, -4]
  | 1 => ![-2, -2, -2, 3, 3, -1]
  | 2 => ![3, 3, 3, 1, 1, -4]
  | 3 => ![-1, -1, -1, 3, 3, 6]
  | 4 => ![3, 3, 3, 1, 1, 8]

def op_3688_slicing_dimension_six_le_five_intVal (b : Bool) : ℤ := if b then 1 else -1

def op_3688_slicing_dimension_six_le_five_evalL (j : Fin 5) (v : Fin 6 → Bool) : ℤ :=
  ∑ i : Fin 6, op_3688_slicing_dimension_six_le_five_p6 j i * op_3688_slicing_dimension_six_le_five_intVal (v i)

theorem op_3688_slicing_dimension_six_le_five_paterson_sliced_bool :
    ∀ (v : Fin 6 → Bool) (i : Fin 6),
      ∃ j : Fin 5,
        let v' := Function.update v i (not (v i))
        op_3688_slicing_dimension_six_le_five_evalL j v * op_3688_slicing_dimension_six_le_five_evalL j v' < 0 := by
  decide

def op_3688_slicing_dimension_six_le_five_L (j : Fin 5) : AffineMap ℝ (Fin 6 → ℝ) ℝ :=
  (∑ i : Fin 6, (op_3688_slicing_dimension_six_le_five_p6 j i : ℝ) • (LinearMap.proj i : (Fin 6 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

lemma op_3688_slicing_dimension_six_le_five_L_apply (j : Fin 5) (x : Fin 6 → ℝ) :
    op_3688_slicing_dimension_six_le_five_L j x = ∑ i : Fin 6, (op_3688_slicing_dimension_six_le_five_p6 j i : ℝ) * x i := by
  simp [op_3688_slicing_dimension_six_le_five_L, LinearMap.toAffineMap]

lemma op_3688_slicing_dimension_six_le_five_intVal_of_real (x : ℝ) (hx : x = 1 ∨ x = -1) :
    ((op_3688_slicing_dimension_six_le_five_intVal (if x = 1 then true else false) : ℤ) : ℝ) = x := by
  rcases hx with rfl | rfl
  · simp [op_3688_slicing_dimension_six_le_five_intVal]
  · have : (-1 : ℝ) ≠ 1 := by norm_num
    simp [op_3688_slicing_dimension_six_le_five_intVal, this]

lemma op_3688_slicing_dimension_six_le_five_intVal_update (x : ℝ) (hx : x = 1 ∨ x = -1) :
    ((op_3688_slicing_dimension_six_le_five_intVal (not (if x = 1 then true else false)) : ℤ) : ℝ) = -x := by
  rcases hx with rfl | rfl
  · simp [op_3688_slicing_dimension_six_le_five_intVal]
  · have : (-1 : ℝ) ≠ 1 := by norm_num
    simp [op_3688_slicing_dimension_six_le_five_intVal, this]

lemma op_3688_slicing_dimension_six_le_five_intVal_v' (x : Fin 6 → ℝ) (hx : ∀ j, x j = 1 ∨ x j = -1) (i : Fin 6) (k : Fin 6) :
    let v : Fin 6 → Bool := fun j => if x j = 1 then true else false
    let v' := Function.update v i (not (v i))
    let y := Function.update x i (-x i)
    ((op_3688_slicing_dimension_six_le_five_intVal (v' k) : ℤ) : ℝ) = y k := by
  intro v v' y
  by_cases h : k = i
  · subst h
    simp only [v', y, Function.update_self]
    exact op_3688_slicing_dimension_six_le_five_intVal_update (x k) (hx k)
  · simp only [v', y, Function.update_of_ne h]
    exact op_3688_slicing_dimension_six_le_five_intVal_of_real (x k) (hx k)

/-- In dimension 6, at most 5 affine hyperplanes strictly slice every edge of {-1, 1}⁶. -/
theorem op_3688_slicing_dimension_six_le_five :
    let S (n : ℕ) : ℕ := sInf {m : ℕ | ∃ L : Fin m → AffineMap ℝ (Fin n → ℝ) ℝ, ∀ x y : Fin n → ℝ, ((∀ j : Fin n, x j = 1 ∨ x j = -1) ∧ ∃ i : Fin n, y = Function.update x i (-x i)) → ∃ j : Fin m, L j x * L j y < 0}
    S 6 ≤ 5 := by
  intro S
  change sInf _ ≤ 5
  apply Nat.sInf_le
  refine ⟨op_3688_slicing_dimension_six_le_five_L, ?_⟩
  intro x y h
  rcases h with ⟨hx, i, rfl⟩
  let v : Fin 6 → Bool := fun j => if x j = 1 then true else false
  let v' : Fin 6 → Bool := Function.update v i (not (v i))
  obtain ⟨j, hj⟩ := op_3688_slicing_dimension_six_le_five_paterson_sliced_bool v i
  use j
  rw [op_3688_slicing_dimension_six_le_five_L_apply, op_3688_slicing_dimension_six_le_five_L_apply]
  have hx_eval : ((op_3688_slicing_dimension_six_le_five_evalL j v : ℤ) : ℝ) = ∑ k : Fin 6, (op_3688_slicing_dimension_six_le_five_p6 j k : ℝ) * x k := by
    simp only [op_3688_slicing_dimension_six_le_five_evalL, push_cast]
    apply Finset.sum_congr rfl
    intro k _
    change (op_3688_slicing_dimension_six_le_five_p6 j k : ℝ) * ((op_3688_slicing_dimension_six_le_five_intVal (v k) : ℤ) : ℝ) = _
    rw [show ((op_3688_slicing_dimension_six_le_five_intVal (v k) : ℤ) : ℝ) = x k from op_3688_slicing_dimension_six_le_five_intVal_of_real (x k) (hx k)]
  have hy_eval : ((op_3688_slicing_dimension_six_le_five_evalL j v' : ℤ) : ℝ) = ∑ k : Fin 6, (op_3688_slicing_dimension_six_le_five_p6 j k : ℝ) * (Function.update x i (-x i)) k := by
    simp only [op_3688_slicing_dimension_six_le_five_evalL, push_cast]
    apply Finset.sum_congr rfl
    intro k _
    change (op_3688_slicing_dimension_six_le_five_p6 j k : ℝ) * ((op_3688_slicing_dimension_six_le_five_intVal (v' k) : ℤ) : ℝ) = _
    rw [show ((op_3688_slicing_dimension_six_le_five_intVal (v' k) : ℤ) : ℝ) = (Function.update x i (-x i)) k from op_3688_slicing_dimension_six_le_five_intVal_v' x hx i k]
  rw [← hx_eval, ← hy_eval]
  exact_mod_cast hj
