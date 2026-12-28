import AFTD.Prelude

/-!
# bipartite_rectangle_degree_sum

Topic: graphs   Node: e70f98a5994c

Provenance: helper lemma. Helper toward OP-3897, arXiv:2612.27174 §4. Count split row pairs in the graph of diagonals. Inspired by the matching reduction for OP-3190, with integer charges for components in place of rational edge weights.

Let D be a symmetric relation on a finite set and A a nonempty subset. If each vertex in A has degree at least two and the size of A plus its number of neighbors outside A is at least r+1, then the sum of all degrees is at least 2r.
-/

theorem bipartite_rectangle_degree_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : ι → ι → Prop) [DecidableRel D] (A : Finset ι) (r : ℕ)
    (sym : ∀ i j, D i j → D j i) (ne : A.Nonempty)
    (two : ∀ i ∈ A, 2 ≤ (Finset.univ.filter (D i)).card)
    (many : ∀ i ∈ A, r + 1 ≤ A.card + (Aᶜ.filter (D i)).card) :
    2 * r ≤ ∑ i, (Finset.univ.filter (D i)).card := by
  rw [← Finset.sum_add_sum_compl A (fun i => (Finset.univ.filter (D i)).card)]
  by_cases h : r ≤ A.card
  · calc
      2 * r ≤ 2 * A.card := Nat.mul_le_mul_left 2 h
      _ = ∑ _i ∈ A, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ i ∈ A, (Finset.univ.filter (D i)).card := Finset.sum_le_sum two
      _ ≤ _ := Nat.le_add_right _ _
  have bound : r ≤ ∑ i ∈ A, (Aᶜ.filter (D i)).card := by
    calc
      r ≤ A.card * (r + 1 - A.card) := by
        have ha : 1 ≤ A.card := Finset.card_pos.mpr ne
        have hm := Nat.mul_le_mul_right (r - A.card) ha
        rw [one_mul] at hm
        rw [show r + 1 - A.card = (r - A.card) + 1 by omega, mul_add, mul_one]
        omega
      _ = ∑ _i ∈ A, (r + 1 - A.card) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have := many i hi
        omega
  let f : ι → ι → ℕ := fun i j => if D i j then 1 else 0
  have count (i : ι) (S : Finset ι) :
      (S.filter (D i)).card = ∑ j ∈ S, f i j := by
    dsimp [f]
    rw [← Finset.sum_filter]
    simp
  have cut : (∑ i ∈ A, (Aᶜ.filter (D i)).card) =
      ∑ j ∈ Aᶜ, (A.filter (D j)).card := by
    calc
      _ = ∑ i ∈ A, ∑ j ∈ Aᶜ, f i j :=
        Finset.sum_congr rfl (fun i _ => count i Aᶜ)
      _ = ∑ j ∈ Aᶜ, ∑ i ∈ A, f i j := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [count]
        apply Finset.sum_congr rfl
        intro i _
        have hiff : D i j ↔ D j i := ⟨sym i j, sym j i⟩
        simp only [f, hiff]
  have sub (S : Finset ι) (i : ι) :
      (S.filter (D i)).card ≤ (Finset.univ.filter (D i)).card := by
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  rw [two_mul]
  apply Nat.add_le_add
  · exact bound.trans (Finset.sum_le_sum fun i _ => sub Aᶜ i)
  · rw [cut] at bound
    exact bound.trans (Finset.sum_le_sum fun i _ => sub A i)
