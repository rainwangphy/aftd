import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalDirectionCenters
import AFTD.Kb.Tcs.BonsaiTerminalCenterWidth

/-!
# bonsai_terminal_thin_rank

Topic: combinatorics   Node: dd5a8c7bf8d6

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2536. Terminal quotients and pole means, experiments 70064, 79915, 79933 and 80108.

Suppose a polynomial W vanishes on the two lines X=1 and Y=1, and has total degrees between N−4 and N−1. If all nonzero integer combinations of the Y rows have the same support mean, every two by two minor of the coefficient matrix vanishes.
-/

namespace BonsaiCentroid
open Finset Polynomial
noncomputable section
open scoped Classical
set_option maxHeartbeats 700000
variable {W : Table} {j i k r s : ℕ}

lemma many (P : Polynomial ℤ) (hz : P.eval 1 = 0) (h : j ∈ P.support) :
    2 ≤ P.support.card := by
  by_contra! lt
  have small := Finset.card_le_one.mp (show P.support.card ≤ 1 by omega)
  rw [eval_eq_sum,Polynomial.sum] at hz
  rw [Finset.sum_eq_single_of_mem j h (fun a ha e => absurd (small a ha j h) e)] at hz
  exact (Polynomial.mem_support_iff.mp h) (by simpa using hz)

lemma alone (t : tie W) (hz : ∀ i, (W.coeff i).eval 1 = 0) (size : (poles W).card ≤ 3)
    (h : col W r j ≠ 0) (g : col W s k ≠ 0)
    (sep : col W r j * col W s k ≠ col W s j * col W r k) :
    (poles W).card * j = ∑ x ∈ poles W, x := by
  obtain ⟨c,hc⟩ := avoid h
  have z : (probe W c).eval 1 = 0 := by
    simp [probe,eval_finsetSum,hz]
  have km : k ∈ (probe W c).support := by
    rw [hc]
    exact mem_sdiff.mpr ⟨active g, fun e => sep ((mem_filter.mp e).2 s)⟩
  have a := many _ z km
  rw [hc] at a
  have x := card_sdiff_add_card_eq_card (show dir W r j ⊆ poles W from filter_subset _ _)
  have one := card_le_one.mp (show (dir W r j).card ≤ 1 by omega)
  have only : dir W r j = {j} := by
    ext i
    rw [mem_singleton]
    exact ⟨fun e => one _ e _ (belongs h), fun e => e.symm ▸ belongs h⟩
  simpa only [only,sum_singleton,card_singleton,one_mul] using center t h

lemma narrow (t : tie W) (hz : ∀ i, (W.coeff i).eval 1 = 0) (size : (poles W).card ≤ 3) :
    ∀ i j k l, col W i j * col W k l = col W i l * col W k j := by
  have aux (r j s k : ℕ) (nz : col W r j * col W s k ≠ 0) :
      col W r j * col W s k = col W s j * col W r k := by
    have h := left_ne_zero_of_mul nz
    have g := right_ne_zero_of_mul nz
    by_contra bad
    have a := alone t hz size h g bad
    have b := alone t hz size g h (by simpa only [mul_comm] using bad)
    have p : j = k := Nat.eq_of_mul_eq_mul_left
      (card_pos.mpr (show (poles W).Nonempty from ⟨j, active h⟩)) (a.trans b.symm)
    subst k
    exact bad (mul_comm _ _)
  intro i j k l
  by_cases a : col W i j * col W k l = 0
  · by_cases b : col W i l * col W k j = 0
    · exact a.trans b.symm
    · rw [aux _ _ _ _ b,mul_comm]
  · rw [aux _ _ _ _ a,mul_comm]

lemma few (S : Finset ℕ) (h : ∀ j ∈ S, ∀ k ∈ S, j ≤ k + 2) : S.card ≤ 3 := by
  rcases S.eq_empty_or_nonempty with e|u
  · simp [e]
  let a := S.min' u
  have sub : S ⊆ {a,a+1,a+2} := by
    intro i hi
    have q : a ≤ i := Finset.min'_le S i hi
    have r : i ≤ a + 2 := h i hi a (Finset.min'_mem S u)
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card sub).trans card_le_three

end
end BonsaiCentroid

open BonsaiCentroid in
theorem bonsai_terminal_thin_rank (W : Polynomial (Polynomial ℤ)) (N : ℕ)
    (band : Band W N 3) (eq : W.eval 1 = 0)
    (hz : ∀ i, (W.coeff i).eval 1 = 0) (t : tie W) :
    ∀ i j k l, (W.coeff i).coeff j * (W.coeff k).coeff l =
        (W.coeff i).coeff l * (W.coeff k).coeff j := by
  exact narrow t hz (few _ (bonsai_terminal_center_width W N 3 1 1 band eq
    (by decide) (by decide) t))
