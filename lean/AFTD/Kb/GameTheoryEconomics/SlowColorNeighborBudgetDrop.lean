import AFTD.Prelude

/-!
# slow_color_neighbor_budget_drop

Topic: combinatorial_games   Node: 187a01e46f14

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

An accounting inequality for truncated neighbor weights. If at least p+1 neighbors are marked, selected neighbors have total weight at least p+1, and the weight of each unselected marked neighbor drops, the budget falls by at least twice p+1.
-/

open Finset in
theorem slow_color_neighbor_budget_drop {V : Type*} [DecidableEq V]
    (D A I : Finset V) (f g : V → ℕ) (p : ℕ)
    (m : p+1 ≤ (D ∩ A).card)
    (sum : p+1 ≤ ∑ y ∈ D ∩ I, f y)
    (weak : ∀ y ∈ D \ I, g y ≤ f y)
    (strict : ∀ y ∈ D \ I, y ∈ A → g y < f y) :
    (∑ y ∈ D \ I, (1 + min p (g y))) + 2*(p+1) ≤
      ∑ y ∈ D, (1 + min (p+1) (f y)) := by
  classical
  let a := fun y => 1 + min (p+1) (f y)
  let b := fun y => 1 + min p (g y)
  have h : p+1 ≤ ∑ y ∈ D ∩ I, min (p+1) (f y) := by
    by_cases high : ∃ y ∈ D ∩ I, p+1 ≤ f y
    · obtain ⟨y,hy,hf⟩ := high
      have u := single_le_sum (f := fun x => min (p+1) (f x)) (fun _ _ => Nat.zero_le _) hy
      simpa only [min_eq_left hf] using u
    · push Not at high
      refine sum.trans ?_
      exact sum_le_sum (fun y hy => le_min (high y hy).le le_rfl)
  have left : (D ∩ I).card + (p+1) ≤ ∑ y ∈ D ∩ I, a y := by
    simp only [a, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    omega
  have right : (∑ y ∈ D \ I, b y) + ((D \ I) ∩ A).card ≤ ∑ y ∈ D \ I, a y := by
    have h' : (∑ y ∈ D \ I, (b y + if y ∈ A then 1 else 0)) ≤ ∑ y ∈ D \ I, a y := by
      apply sum_le_sum
      intro y hy
      have w := weak y hy
      dsimp only [a,b]
      split
      next e => have := strict y hy e; omega
      next => omega
    rw [sum_add_distrib,← sum_filter] at h'
    have e : (D \ I).filter (fun y => y ∈ A) = (D \ I) ∩ A := by ext; simp
    simpa only [e,sum_const,smul_eq_mul,mul_one] using h'
  have cov : D ∩ A ⊆ (D ∩ I) ∪ ((D \ I) ∩ A) := by
    intro y hy
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  have count := (card_le_card cov).trans (card_union_le _ _)
  change (∑ y ∈ D \ I, b y) + _ ≤ ∑ y ∈ D, a y
  have hsplit := sum_inter_add_sum_sdiff D I a
  omega
