import AFTD.Prelude
import AFTD.Kb.NumberTheory.FourPointPrimitiveBoundaryKernelIsAtom
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# four_point_same_zero_equal_sum_kernels_eq

Topic: elementary_number_theory   Node: eda79a3ec396

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (four-column boundary reduction)

Two kernel vectors in the same boundary face with the same nonzero coordinate sum coincide when a strictly positive rank-two kernel vector exists.
-/

open Finset

theorem four_point_same_zero_kernels_proportional
    (a b x u y : Fin 4 → ℤ) (hx : ∀ i, 0 < x i)
    (hxa : (∑ i, x i*a i)=0) (hxb : (∑ i, x i*b i)=0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hua : (∑ i, u i*a i)=0) (hub : (∑ i, u i*b i)=0)
    (hya : (∑ i, y i*a i)=0) (hyb : (∑ i, y i*b i)=0)
    (k : Fin 4) (hk : u k=0) (hyk : y k=0) :
    ∀ i j, u i*y j=u j*y i := by
  have hprop : ∀ i j, u i * y j = u j * y i := by
    fin_cases k
    · -- k = 0: u 0 = 0, y 0 = 0
      have hu0 : u 0 = 0 := hk
      have hy0 : y 0 = 0 := hyk
      have hua' : u 1 * a 1 + u 2 * a 2 + u 3 * a 3 = 0 := by
        have := hua; simp only [Fin.sum_univ_four] at this; rw [hu0] at this; linarith
      have hub' : u 1 * b 1 + u 2 * b 2 + u 3 * b 3 = 0 := by
        have := hub; simp only [Fin.sum_univ_four] at this; rw [hu0] at this; linarith
      have hya' : y 1 * a 1 + y 2 * a 2 + y 3 * a 3 = 0 := by
        have := hya; simp only [Fin.sum_univ_four] at this; rw [hy0] at this; linarith
      have hyb' : y 1 * b 1 + y 2 * b 2 + y 3 * b 3 = 0 := by
        have := hyb; simp only [Fin.sum_univ_four] at this; rw [hy0] at this; linarith
      have hminors : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 1 * b 3 - a 3 * b 1 ≠ 0 := by
        by_contra! h
        rcases h with ⟨h12, h13⟩
        have hid := four_point_primitive_boundary_kernel_is_atom_helper_x0 a b x hxa hxb
        rw [h12, h13] at hid
        have hid2 : x 0 * (a 0 * b 1 - a 1 * b 0) = 0 := by linarith
        have hx0 : x 0 ≠ 0 := (hx 0).ne'
        have : a 0 * b 1 - a 1 * b 0 = 0 := by
          cases mul_eq_zero.mp hid2 with
          | inl h => exact False.elim (hx0 h)
          | inr h => exact h
        exact hind this
      rcases hminors with h12ne | h13ne
      · have ⟨h12, h13, h23⟩ := four_point_primitive_boundary_kernel_is_atom_helper_3
          (a 1) (a 2) (a 3) (b 1) (b 2) (b 3) (u 1) (u 2) (u 3) (y 1) (y 2) (y 3)
          hua' hub' hya' hyb' h12ne
        intro i j
        fin_cases i <;> fin_cases j <;> dsimp <;>
          first
          | rfl
          | exact h12 | exact h12.symm
          | exact h13 | exact h13.symm
          | exact h23 | exact h23.symm
          | (rw [hu0, hy0]; ring)
      · have hua'' : u 1 * a 1 + u 3 * a 3 + u 2 * a 2 = 0 := by linarith
        have hub'' : u 1 * b 1 + u 3 * b 3 + u 2 * b 2 = 0 := by linarith
        have hya'' : y 1 * a 1 + y 3 * a 3 + y 2 * a 2 = 0 := by linarith
        have hyb'' : y 1 * b 1 + y 3 * b 3 + y 2 * b 2 = 0 := by linarith
        have ⟨h13, h12, h32⟩ := four_point_primitive_boundary_kernel_is_atom_helper_3
          (a 1) (a 3) (a 2) (b 1) (b 3) (b 2) (u 1) (u 3) (u 2) (y 1) (y 3) (y 2)
          hua'' hub'' hya'' hyb'' h13ne
        intro i j
        fin_cases i <;> fin_cases j <;> dsimp <;>
          first
          | rfl
          | exact h12 | exact h12.symm
          | exact h13 | exact h13.symm
          | exact h32 | exact h32.symm
          | (rw [hu0, hy0]; ring)
    · -- k = 1: u 1 = 0, y 1 = 0
      have hu1 : u 1 = 0 := hk
      have hy1 : y 1 = 0 := hyk
      have hua' : u 0 * a 0 + u 2 * a 2 + u 3 * a 3 = 0 := by
        have := hua; simp only [Fin.sum_univ_four] at this; rw [hu1] at this; linarith
      have hub' : u 0 * b 0 + u 2 * b 2 + u 3 * b 3 = 0 := by
        have := hub; simp only [Fin.sum_univ_four] at this; rw [hu1] at this; linarith
      have hya' : y 0 * a 0 + y 2 * a 2 + y 3 * a 3 = 0 := by
        have := hya; simp only [Fin.sum_univ_four] at this; rw [hy1] at this; linarith
      have hyb' : y 0 * b 0 + y 2 * b 2 + y 3 * b 3 = 0 := by
        have := hyb; simp only [Fin.sum_univ_four] at this; rw [hy1] at this; linarith
      have hminors : a 0 * b 2 - a 2 * b 0 ≠ 0 ∨ a 0 * b 3 - a 3 * b 0 ≠ 0 := by
        by_contra! h
        rcases h with ⟨h02, h03⟩
        have hid := four_point_primitive_boundary_kernel_is_atom_helper_x1 a b x hxa hxb
        rw [h02, h03] at hid
        have hid2 : x 1 * (a 0 * b 1 - a 1 * b 0) = 0 := by linarith
        have hx1 : x 1 ≠ 0 := (hx 1).ne'
        have : a 0 * b 1 - a 1 * b 0 = 0 := by
          cases mul_eq_zero.mp hid2 with
          | inl h => exact False.elim (hx1 h)
          | inr h => exact h
        exact hind this
      rcases hminors with h02ne | h03ne
      · have ⟨h02, h03, h23⟩ := four_point_primitive_boundary_kernel_is_atom_helper_3
          (a 0) (a 2) (a 3) (b 0) (b 2) (b 3) (u 0) (u 2) (u 3) (y 0) (y 2) (y 3)
          hua' hub' hya' hyb' h02ne
        intro i j
        fin_cases i <;> fin_cases j <;> dsimp <;>
          first
          | rfl
          | exact h02 | exact h02.symm
          | exact h03 | exact h03.symm
          | exact h23 | exact h23.symm
          | (rw [hu1, hy1]; ring)
      · have hua'' : u 0 * a 0 + u 3 * a 3 + u 2 * a 2 = 0 := by linarith
        have hub'' : u 0 * b 0 + u 3 * b 3 + u 2 * b 2 = 0 := by linarith
        have hya'' : y 0 * a 0 + y 3 * a 3 + y 2 * a 2 = 0 := by linarith
        have hyb'' : y 0 * b 0 + y 3 * b 3 + y 2 * b 2 = 0 := by linarith
        have ⟨h03, h02, h32⟩ := four_point_primitive_boundary_kernel_is_atom_helper_3
          (a 0) (a 3) (a 2) (b 0) (b 3) (b 2) (u 0) (u 3) (u 2) (y 0) (y 3) (y 2)
          hua'' hub'' hya'' hyb'' h03ne
        intro i j
        fin_cases i <;> fin_cases j <;> dsimp <;>
          first
          | rfl
          | exact h02 | exact h02.symm
          | exact h03 | exact h03.symm
          | exact h32 | exact h32.symm
          | (rw [hu1, hy1]; ring)
    · -- k = 2: u 2 = 0, y 2 = 0
      have hu2 : u 2 = 0 := hk
      have hy2 : y 2 = 0 := hyk
      have hua' : u 0 * a 0 + u 1 * a 1 + u 3 * a 3 = 0 := by
        have := hua; simp only [Fin.sum_univ_four] at this; rw [hu2] at this; linarith
      have hub' : u 0 * b 0 + u 1 * b 1 + u 3 * b 3 = 0 := by
        have := hub; simp only [Fin.sum_univ_four] at this; rw [hu2] at this; linarith
      have hya' : y 0 * a 0 + y 1 * a 1 + y 3 * a 3 = 0 := by
        have := hya; simp only [Fin.sum_univ_four] at this; rw [hy2] at this; linarith
      have hyb' : y 0 * b 0 + y 1 * b 1 + y 3 * b 3 = 0 := by
        have := hyb; simp only [Fin.sum_univ_four] at this; rw [hy2] at this; linarith
      have ⟨h01, h03, h13⟩ := four_point_primitive_boundary_kernel_is_atom_helper_3
        (a 0) (a 1) (a 3) (b 0) (b 1) (b 3) (u 0) (u 1) (u 3) (y 0) (y 1) (y 3)
        hua' hub' hya' hyb' hind
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp <;>
        first
        | rfl
        | exact h01 | exact h01.symm
        | exact h03 | exact h03.symm
        | exact h13 | exact h13.symm
        | (rw [hu2, hy2]; ring)
    · -- k = 3: u 3 = 0, y 3 = 0
      have hu3 : u 3 = 0 := hk
      have hy3 : y 3 = 0 := hyk
      have hua' : u 0 * a 0 + u 1 * a 1 + u 2 * a 2 = 0 := by
        have := hua; simp only [Fin.sum_univ_four] at this; rw [hu3] at this; linarith
      have hub' : u 0 * b 0 + u 1 * b 1 + u 2 * b 2 = 0 := by
        have := hub; simp only [Fin.sum_univ_four] at this; rw [hu3] at this; linarith
      have hya' : y 0 * a 0 + y 1 * a 1 + y 2 * a 2 = 0 := by
        have := hya; simp only [Fin.sum_univ_four] at this; rw [hy3] at this; linarith
      have hyb' : y 0 * b 0 + y 1 * b 1 + y 2 * b 2 = 0 := by
        have := hyb; simp only [Fin.sum_univ_four] at this; rw [hy3] at this; linarith
      have ⟨h01, h02, h12⟩ := four_point_primitive_boundary_kernel_is_atom_helper_3
        (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (u 0) (u 1) (u 2) (y 0) (y 1) (y 2)
        hua' hub' hya' hyb' hind
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp <;>
        first
        | rfl
        | exact h01 | exact h01.symm
        | exact h02 | exact h02.symm
        | exact h12 | exact h12.symm
        | (rw [hu3, hy3]; ring)
  exact hprop

theorem four_point_same_zero_equal_sum_kernels_eq
    (a b x u y : Fin 4 → ℤ) (hx : ∀ i, 0 < x i)
    (hxa : (∑ i, x i*a i)=0) (hxb : (∑ i, x i*b i)=0)
    (hind : a 0*b 1-a 1*b 0 ≠ 0)
    (hua : (∑ i, u i*a i)=0) (hub : (∑ i, u i*b i)=0)
    (hya : (∑ i, y i*a i)=0) (hyb : (∑ i, y i*b i)=0)
    (k : Fin 4) (hk : u k=0) (hyk : y k=0)
    (heq : (∑ i,u i)=(∑ i,y i)) (hsum : (∑ i,u i)≠0) : u=y := by
  have hp := four_point_same_zero_kernels_proportional a b x u y hx hxa hxb hind hua hub hya hyb k hk hyk
  funext i
  have hh : u i * (∑ j,y j) = y i * (∑ j,u j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      u i * y j = u j * y i := hp i j
      _ = y i * u j := mul_comm _ _
  rw [←heq] at hh
  have hh' : (u i-y i)*(∑ j,u j)=0 := by nlinarith
  have := (mul_eq_zero.mp hh').resolve_right hsum
  linarith
