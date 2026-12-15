import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583SeventhRowPair
import AFTD.Kb.Tcs.Op3583SeventhRowDiagonal
import AFTD.Kb.Tcs.Op3583SeventhRow
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_seventh_directions

Topic: combinatorics   Node: 7c28ca9fe59c

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

A finite nonempty family of positive radii and unit directions in dimension eight satisfying all seven weighted angular equations has cardinality at least 240. At 240 all radii coincide and the directions are pairwise distinct.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_directions {ι : Type} [Fintype ι] [Nonempty ι]
    (v : ι → EuclideanSpace ℝ (Fin 8)) (hv : ∀ i, ‖v i‖ = 1)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hm : ∀ l : Fin 7, ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
      (∑ i, (r i)^7 * op3583_radial l ((r i+(r i)⁻¹)/2) *
        op3583_angle l (inner ℝ u (v i))) = 0) :
    240 ≤ Fintype.card ι ∧
      (Fintype.card ι = 240 → (∀ i j, r i = r j) ∧ Function.Injective v) := by
  classical
  let F := fun i j => op3583_seventh_row (r i) (r j) (inner ℝ (v j) (v i))
  have hs (j : ι) : ∑ i, F i j = (Fintype.card ι : ℝ)*(r j)^14 := by
    unfold F op3583_seventh_row
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [add_eq_left]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro l _
    let g := op3583_radial l ((r j+(r j)⁻¹)/2)
    trans (r j)^7/g * (∑ i, (r i)^7 * op3583_radial l ((r i+(r i)⁻¹)/2) *
        op3583_angle l (inner ℝ (v j) (v i)))
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp only [g]
      ring
    rw [hm l _ (hv j),mul_zero]
  let P := fun i j => F i j + F j i
  have hp (i j : ι) : 0 ≤ P i j ∧ (P i j = 0 → r i = r j) := by
    have hu := abs_real_inner_le_norm (v j) (v i)
    rw [hv,hv,one_mul] at hu
    unfold P F
    rw [real_inner_comm (v j) (v i)]
    exact op3583_seventh_row_pair _ _ _ (hr i) (hr j) hu
  have hd (i : ι) : P i i = 480*(r i)^14 := by
    unfold P F
    rw [real_inner_self_eq_norm_sq,hv,one_pow,op3583_seventh_row_diagonal _ _ (hr i)]
    ring
  let M := ∑ i, (r i)^14
  have hM : 0 < M := sum_pos (fun i _ => pow_pos (hr i) _) univ_nonempty
  have he : ∑ i, (∑ j ∈ univ.erase i, P i j) =
      (2*(Fintype.card ι : ℝ)-480)*M := by
    have h : ∑ i, ∑ j, F i j = (Fintype.card ι : ℝ)*M := by
      rw [sum_comm]
      simp_rw [hs]
      rw [← mul_sum]
    have h' : ∑ i, ∑ j, F j i = (Fintype.card ι : ℝ)*M := by
      rw [sum_comm]; exact h
    have hsum : ∑ i, ∑ j, P i j = 2*(Fintype.card ι : ℝ)*M := by
      simp only [P,sum_add_distrib,h,h']
      ring
    simp_rw [sum_erase_eq_sub (mem_univ _),hd]
    rw [sum_sub_distrib,hsum,← mul_sum]
    unfold M
    ring
  have hnn (i : ι) (_ : i ∈ univ) : 0 ≤ ∑ j ∈ univ.erase i, P i j :=
    sum_nonneg (fun j _ => (hp i j).1)
  constructor
  · have hh := sum_nonneg hnn
    rw [he] at hh
    have hl : (240 : ℝ) ≤ Fintype.card ι := by
      linarith [nonneg_of_mul_nonneg_left hh hM]
    exact_mod_cast hl
  · intro hcard
    rw [hcard] at he
    norm_num only [Nat.cast_ofNat,zero_mul] at he
    have hoff (i j : ι) (hne : j ≠ i) : P i j = 0 := by
      have hi := (sum_eq_zero_iff_of_nonneg hnn).mp he i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun k _ => (hp i k).1)).mp hi j
        (mem_erase.mpr ⟨hne,mem_univ _⟩)
    have heq (i j : ι) : r i = r j := by
      by_cases hij : j = i
      · rw [hij]
      exact (hp i j).2 (hoff i j hij)
    refine ⟨heq,?_⟩
    intro i j hij
    by_contra hn
    have hz := hoff i j (Ne.symm hn)
    have hsame : P i j = P i i := by simp only [P,F,← hij,← heq i j]
    rw [hsame,hd] at hz
    have hi := hr i
    exact (by positivity : (0:ℝ) < 480*(r i)^14).ne' hz
