import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarFourAtomStrictTriangleAreaFalse

/-!
# planar_four_rank_two_atom_strict_triangle_area_false

Topic: elementary_number_theory   Node: d4f870945860

Provenance: helper lemma.

A rank-two four-support planar atom need not be strictly shorter than the largest triangle determinant of its support.
-/

theorem planar_four_rank_two_atom_strict_triangle_area_false :
  ¬ (∀ (v : Fin 4 → ℤ × ℤ) (x : Fin 4 → ℕ),
      Function.Injective v → (∀ i, 0 < x i) →
      (∃ i j, (v i).1*(v j).2-(v i).2*(v j).1 ≠ 0) →
      (∑ i, (x i : ℤ) • v i) = 0 →
      (∀ y : Fin 4 → ℕ, (∀ i, y i ≤ x i) →
        (∑ i, (y i : ℤ) • v i) = 0 → y=0 ∨ y=x) →
      ∃ i j k : Fin 4, (∑ i, x i) + 1 ≤
        (((v j).1-(v i).1)*((v k).2-(v i).2)-
         ((v j).2-(v i).2)*((v k).1-(v i).1)).natAbs) := by
  intro h
  have hrank : ∃ i j : Fin 4,
      (davenport_area_example_v i).1*(davenport_area_example_v j).2-
      (davenport_area_example_v i).2*(davenport_area_example_v j).1 ≠ 0 := by
    refine ⟨0,1,?_⟩
    norm_num [davenport_area_example_v]
  obtain ⟨i,j,k,hgt⟩ := h davenport_area_example_v davenport_area_example_x
    davenport_area_example_inj davenport_area_example_pos hrank
    davenport_area_example_sum davenport_area_example_min
  have hh := davenport_area_example_bound i j k
  norm_num [davenport_area_example_x,Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_def] at hgt
  omega
