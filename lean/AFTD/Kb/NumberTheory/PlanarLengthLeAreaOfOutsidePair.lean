import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# planar_length_le_area_of_outside_pair

Topic: elementary_number_theory   Node: 90262696c243

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

If two anchors have determinant at least the number of outside terms, some triangle on that pair has signed doubled area at least the total sequence length.
-/

open Finset

theorem planar_length_le_area_of_outside_pair
    (n : ℕ) (a b x : Fin n → ℤ) (hx : ∀ k, 0 ≤ x k)
    (ha : (∑ k, x k * a k) = 0) (hb : (∑ k, x k * b k) = 0)
    (i j : Fin n) (hd : 0 < a i*b j-a j*b i)
    (hout : ∑ k ∈ (univ.erase i).erase j, x k ≤ a i*b j-a j*b i) :
    ∃ k, (∑ t, x t) ≤
      (a j-a i)*(b k-b i)-(b j-b i)*(a k-a i) := by
  classical
  let D := a i*b j-a j*b i
  let L := ∑ t, x t
  let A := fun k => (a j-a i)*(b k-b i)-(b j-b i)*(a k-a i)
  let S := (univ.erase i).erase j
  have hij : i ≠ j := by
    intro h
    subst j
    simp at hd
  have hi : A i = 0 := by simp [A]
  have hj : A j = 0 := by dsimp [A]; ring
  have hsum : (∑ k, x k * A k) = L * D := by
    calc
      _ = ∑ k, ((x k*b k)*(a j-a i) - (x k*a k)*(b j-b i) + x k*D) := by
        apply sum_congr rfl
        intro k hk
        dsimp [A,D]
        ring
      _ = L*D := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ha, hb]
        simp [L]
  have hrest : (∑ k ∈ S, x k * A k) = L*D := by
    have e := sum_erase_add (univ.erase i) (f := fun k => x k * A k)
      (show j ∈ univ.erase i by simp [Ne.symm hij])
    have f := sum_erase_add (univ : Finset (Fin n)) (f := fun k => x k * A k) (mem_univ i)
    rw [hj, mul_zero, add_zero] at e
    rw [hi, mul_zero, add_zero] at f
    exact e.trans (f.trans hsum)
  change ∃ k, L ≤ A k
  by_contra! hall
  have hL : 0 < L := by simpa only [hi] using hall i
  have harr : ∀ k, A k ≤ L-1 := fun k => by have := hall k; omega
  have bound := calc
    L * D = ∑ k ∈ S, x k * A k := hrest.symm
    _ ≤ ∑ k ∈ S, x k * (L-1) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (harr k) (hx k)
    _ = (∑ k ∈ S, x k)*(L-1) := (sum_mul ..).symm
    _ ≤ D*(L-1) := mul_le_mul_of_nonneg_right hout (by omega)
  change 0 < D at hd
  nlinarith
