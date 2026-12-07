import AFTD.Prelude

/-!
# planar_four_atom_strict_triangle_area_false

Topic: elementary_number_theory   Node: 66d700c53b18

Provenance: helper lemma.

A four-support planar atom need not be strictly shorter than the largest triangle determinant of its support.
-/

open scoped BigOperators

def davenport_area_example_v : Fin 4 → ℤ × ℤ := ![(-2,-2),(1,2),(-2,1),(1,-1)]
def davenport_area_example_x : Fin 4 → ℕ := ![2,3,1,3]

lemma davenport_area_example_inj : Function.Injective davenport_area_example_v := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | solve | rfl
    | solve | (have hf := congrArg Prod.fst hij; norm_num [davenport_area_example_v, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def] at hf)
    | (have hs := congrArg Prod.snd hij; norm_num [davenport_area_example_v, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def] at hs)

lemma davenport_area_example_pos : ∀ i, 0 < davenport_area_example_x i := by
  intro i; fin_cases i <;> norm_num [davenport_area_example_x]

lemma davenport_area_example_sum :
    (∑ i, (davenport_area_example_x i : ℤ) • davenport_area_example_v i) = 0 := by
  apply Prod.ext <;> norm_num [davenport_area_example_v,davenport_area_example_x,Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def]

lemma davenport_area_example_min : ∀ y : Fin 4 → ℕ, (∀ i, y i ≤ davenport_area_example_x i) →
    (∑ i, (y i : ℤ) • davenport_area_example_v i) = 0 → y=0 ∨ y=davenport_area_example_x := by
  intro y hy hs
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have h3 := hy 3
  norm_num [davenport_area_example_x, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def] at h0 h1 h2 h3
  have hfirst := congrArg Prod.fst hs
  have hsecond := congrArg Prod.snd hs
  simp [Fin.sum_univ_four, davenport_area_example_v, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def] at hfirst hsecond
  have hc : (y 0=0 ∧ y 1=0 ∧ y 2=0 ∧ y 3=0) ∨
    (y 0=2 ∧ y 1=3 ∧ y 2=1 ∧ y 3=3) := by omega
  rcases hc with ⟨z0,z1,z2,z3⟩ | ⟨z0,z1,z2,z3⟩
  · left; funext i; fin_cases i
    · simpa using z0
    · simpa using z1
    · simpa using z2
    · simpa using z3
  · right; funext i; fin_cases i
    · simpa [davenport_area_example_x] using z0
    · simpa [davenport_area_example_x] using z1
    · simpa [davenport_area_example_x, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_def] using z2
    · simpa [davenport_area_example_x, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def] using z3

lemma davenport_area_example_bound : ∀ i j k : Fin 4,
    (((davenport_area_example_v j).1-(davenport_area_example_v i).1)*((davenport_area_example_v k).2-(davenport_area_example_v i).2)-
     ((davenport_area_example_v j).2-(davenport_area_example_v i).2)*((davenport_area_example_v k).1-(davenport_area_example_v i).1)).natAbs ≤ 9 := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [davenport_area_example_v, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def]

theorem planar_four_atom_strict_triangle_area_false :
  ¬ (∀ (v : Fin 4 → ℤ × ℤ) (x : Fin 4 → ℕ),
      Function.Injective v → (∀ i, 0 < x i) →
      (∑ i, (x i : ℤ) • v i) = 0 →
      (∀ y : Fin 4 → ℕ, (∀ i, y i ≤ x i) →
        (∑ i, (y i : ℤ) • v i) = 0 → y=0 ∨ y=x) →
      ∃ i j k : Fin 4, (∑ i, x i) + 1 ≤
        (((v j).1-(v i).1)*((v k).2-(v i).2)-
         ((v j).2-(v i).2)*((v k).1-(v i).1)).natAbs) := by
  intro h
  obtain ⟨i,j,k,hgt⟩ := h davenport_area_example_v davenport_area_example_x
    davenport_area_example_inj davenport_area_example_pos davenport_area_example_sum davenport_area_example_min
  have hh := davenport_area_example_bound i j k
  norm_num [davenport_area_example_x,Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def] at hgt
  omega
