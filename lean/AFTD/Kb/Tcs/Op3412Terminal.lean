import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412Diff
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op3412_terminal

Topic: combinatorics   Node: 2e348e44f9bd

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

When a is a bijection from each of two colour classes onto the initial segment of its size and h(i) adds the size of the opposite class to a(i), the sum of the first centered differences of z^m at 2h(i)−(n−1) and n−1−2a(i) over the n vertices is at most 4 n^m.
-/

theorem op3412_terminal {n : ℕ} (m : ℕ) (c : Fin n → Bool) (a h : Fin n → ℕ)
    (hh : ∀ x, h x = a x + (Finset.univ.filter (fun y => c y ≠ c x)).card)
    (hb : ∀ b : Bool, Set.BijOn a (↑(Finset.univ.filter (fun x => c x = b)) : Set (Fin n))
      (↑(Finset.range (Finset.univ.filter (fun x => c x = b)).card) : Set ℕ)) :
    (∑ i, (op3412_diff m 1 (2*(h i : ℤ) - ((n : ℤ)-1)) +
      op3412_diff m 1 (((n : ℤ)-1) - 2*(a i : ℤ)))) ≤ 4*(n : ℤ)^m := by
  let B (b : Bool) := Finset.univ.filter (fun x => c x = b)
  let w (i : Fin n) := op3412_diff m 1 (2*(h i : ℤ) - ((n : ℤ)-1)) +
      op3412_diff m 1 (((n : ℤ)-1) - 2*(a i : ℤ))
  have hc (b : Bool) : Finset.univ.filter (fun x => c x ≠ b) = B (!b) := by
    ext x
    cases b <;> cases hx : c x <;> simp [hx, B]
  have ht (b : Bool) : ((B b).card : ℤ) + (B (!b)).card = n := by
    have ht' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x => c x = b)
    change (B b).card + (Finset.univ.filter (fun x => c x ≠ b)).card = _ at ht'
    rw [hc b, Finset.card_univ, Fintype.card_fin] at ht'
    exact_mod_cast ht'
  have side (b : Bool) : ∑ x ∈ B b, w x =
      2*(n : ℤ)^m - 2*((n : ℤ) - 2*(B b).card)^m := by
    let F : ℕ → ℤ := fun i =>
      (2*(i : ℤ) + (n : ℤ) - 2*(B b).card)^m - ((n : ℤ) - 2*i)^m
    calc
      ∑ x ∈ B b, w x = ∑ i ∈ Finset.range (B b).card, (F (i + 1) - F i) := by
        refine Finset.sum_nbij a (fun _ hx => (hb b).1 hx) (hb b).2.1 (hb b).2.2 ?_
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have ha : (h i : ℤ) = a i + (n : ℤ) - (B b).card := by
          rw [hh i, hi', hc, Nat.cast_add]
          linarith only [ht b]
        simp only [w, F, op3412_diff, ha, Nat.cast_add, Nat.cast_one]
        ring
      _ = F (B b).card - F 0 := Finset.sum_range_sub F _
      _ = _ := by simp only [F, Nat.cast_zero]; ring
  have total : ∑ i, w i = (∑ i ∈ B false, w i) + ∑ i ∈ B true, w i := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun x => c x = false) w
    change (∑ i ∈ B false, w i) +
      (∑ i ∈ Finset.univ.filter (fun x => c x ≠ false), w i) = _ at hsum
    rw [hc false] at hsum
    exact hsum.symm
  change (∑ i, w i) ≤ 4*(n : ℤ)^m
  rw [total, side, side]
  have flip : (n : ℤ) - 2*(B true).card = -((n : ℤ) - 2*(B false).card) := by
    have hflip : ((B false).card : ℤ) + (B true).card = n := ht false
    linarith only [hflip]
  rw [flip]
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_pow]
    linarith only [hm.pow_nonneg ((n : ℤ) - 2*(B false).card)]
  · rw [hm.neg_pow]
    linarith
