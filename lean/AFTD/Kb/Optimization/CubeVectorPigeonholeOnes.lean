import AFTD.Prelude

/-!
# cube_vector_pigeonhole_ones

Topic: convex_analysis   Node: ae07cedb74a4

Provenance: helper lemma. arXiv:2611.31149 Lemma 2

Let $d$ and $r$ be natural numbers, and let $z \in [-1, 1]^d$. If at most $r$ coordinates of $z$ satisfy $-1 < z(i) < 1$, then either the number of coordinates of $z$ equal to $1$ is at least $(d - r)/2$, or the number of coordinates of $z$ equal to $-1$ is at least $(d - r)/2$.
-/

/-- Pigeonhole principle on cube coordinates: either z or -z has many coordinates equal to 1. -/
theorem cube_vector_pigeonhole_ones
    {d r : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (hz_cube : ∀ i : Fin d, z i ∈ Set.Icc (-1 : ℝ) 1)
    (hz_inter : (Finset.univ.filter (fun i : Fin d => -1 < z i ∧ z i < 1)).card ≤ r) :
    (d - r : ℝ) / 2 ≤ ((Finset.univ.filter (fun i : Fin d => z i = 1)).card : ℝ) ∨
    (d - r : ℝ) / 2 ≤ ((Finset.univ.filter (fun i : Fin d => z i = -1)).card : ℝ) := by
  let S_one := Finset.univ.filter (fun i : Fin d => z i = 1)
  let S_neg := Finset.univ.filter (fun i : Fin d => z i = -1)
  let S_inter := Finset.univ.filter (fun i : Fin d => -1 < z i ∧ z i < 1)
  have hz_inter' : S_inter.card ≤ r := hz_inter
  have h_sub : Finset.univ ⊆ S_one ∪ S_neg ∪ S_inter := by
    intro i _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_one, S_neg, S_inter]
    have h := hz_cube i
    rw [Set.mem_Icc] at h
    rcases h with ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h1_eq | h1_lt
    · left; right; exact h1_eq.symm
    rcases eq_or_lt_of_le h2 with h2_eq | h2_lt
    · left; left; exact h2_eq
    · right; exact ⟨h1_lt, h2_lt⟩
  have h_card := Finset.card_le_card h_sub
  have h_union1 := Finset.card_union_le (S_one ∪ S_neg) S_inter
  have h_union2 := Finset.card_union_le S_one S_neg
  have h_univ : (Finset.univ : Finset (Fin d)).card = d := Finset.card_fin d
  have h_ineq : d ≤ S_one.card + S_neg.card + r := by omega
  have h_ineq_real : (d : ℝ) ≤ (S_one.card : ℝ) + (S_neg.card : ℝ) + (r : ℝ) := by
    exact_mod_cast h_ineq
  by_contra! h_not
  linarith
