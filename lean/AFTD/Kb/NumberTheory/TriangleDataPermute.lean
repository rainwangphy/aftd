import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet

/-!
# triangle_data_permute

Topic: elementary_number_theory   Node: fe998939387f

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 (three-point normalization)

The sum and gcd of absolute oriented cofactors are invariant under permuting three planar points.
-/

def triangle_abs_det (a b : ℤ × ℤ) : ℕ := (davenport_det a b).natAbs

def triangle_det_sum (a b c : ℤ × ℤ) : ℕ :=
  triangle_abs_det b c + triangle_abs_det c a + triangle_abs_det a b

def triangle_det_gcd (a b c : ℤ × ℤ) : ℕ :=
  ((triangle_abs_det b c).gcd (triangle_abs_det c a)).gcd (triangle_abs_det a b)

lemma triangle_abs_det_swap (a b : ℤ × ℤ) : triangle_abs_det a b=triangle_abs_det b a := by
  have he : davenport_det b a = -(davenport_det a b) := by dsimp [davenport_det]; ring
  simp [triangle_abs_det,he]


theorem triangle_data_reflect (a b : ℤ × ℤ) (sx sy : ℤ)
    (hsx : sx=1 ∨ sx= -1) (hsy : sy=1 ∨ sy= -1) :
    triangle_abs_det (sx*a.1,sy*a.2) (sx*b.1,sy*b.2) = triangle_abs_det a b := by
  have hdet : davenport_det (sx*a.1,sy*a.2) (sx*b.1,sy*b.2) = sx*sy*davenport_det a b := by
    dsimp [davenport_det]
    ring
  dsimp [triangle_abs_det]
  rw [hdet]
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> simp

theorem triangle_data_permute (P : Fin 3 → ℤ × ℤ) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    triangle_det_sum (P i) (P j) (P k) = triangle_det_sum (P 0) (P 1) (P 2) ∧
    triangle_det_gcd (P i) (P j) (P k) = triangle_det_gcd (P 0) (P 1) (P 2) := by
  have h10 := triangle_abs_det_swap (P 1) (P 0)
  have h20 := triangle_abs_det_swap (P 2) (P 0)
  have h21 := triangle_abs_det_swap (P 2) (P 1)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at * <;>
    simp [triangle_det_sum,triangle_det_gcd,h10,h20,h21,
      Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc,add_comm,add_left_comm,add_assoc]
  all_goals constructor
  all_goals first | ac_rfl | (congr 1; exact Nat.gcd_comm _ _)
