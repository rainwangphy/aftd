import AFTD.Prelude

/-!
# multiallocation_light_item_requires_another

Topic: fair_division   Node: 3f576a8aed4e

Provenance: helper lemma. Helper for the demand-only lower bound for OP-4269, arXiv:2612.35816 §2 and Theorem 3.

Let n ≥ 4 and choose one item e among n+1. Give e weight u > 0 and every other item weight (n+1)u. Suppose an assignment to n agents gives each a total weight which, multiplied by n, is at least the full weight minus n−1 times the maximum single weight. Then each agent owns some item other than e.
-/

open Finset in
theorem multiallocation_light_item_requires_another (n : ℕ) (hn : 4 ≤ n)
    (e : Fin (n+1)) (u : ℝ) (hu : 0 < u) (a : Fin (n+1) → Fin n) :
    let w := fun j => if j = e then u else ((n:ℝ)+1)*u
    (∀ i, (∑ j, w j) - ((n:ℝ)-1) * univ.sup' univ_nonempty w ≤
      (n:ℝ) * ∑ j ∈ univ.filter (fun j => a j = i), w j) →
    ∀ i, ∃ j, j ≠ e ∧ a j = i := by
  intro w ok i
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hw : ∀ j, u ≤ w j := by
    intro j
    dsimp [w]
    split
    · exact le_rfl
    · nlinarith
  have hm : univ.sup' univ_nonempty w ≤ ((n:ℝ)+1)*u := by
    apply sup'_le
    intro j _
    dsimp [w]
    split
    · nlinarith
    · exact le_rfl
  have sumw : (∑ j, w j) = (n:ℝ) * (((n:ℝ)+1)*u) + u := by
    rw [← sum_erase_add _ _ (mem_univ e)]
    have he : ∑ j ∈ univ.erase e, w j = ∑ _j ∈ (univ.erase e), ((n:ℝ)+1)*u :=
      sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [he]
    simp [card_erase_of_mem, w]
  by_contra! none
  have sub : (univ.filter (fun j => a j = i)) ⊆ ({e} : Finset (Fin (n+1))) := by
    intro j hj
    apply mem_singleton.mpr
    by_contra h
    exact none j h (mem_filter.mp hj).2
  have small := sum_le_sum_of_subset_of_nonneg (f := w) sub
    (fun j _ _ => hu.le.trans (hw j))
  rw [sum_singleton, show w e = u by simp [w]] at small
  have h := ok i
  rw [sumw] at h
  have h₁ := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ n-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ n by positivity)
  linarith
