import AFTD.Prelude

/-!
# lev_visit_histogram_support_bound

Topic: combinatorics   Node: 5bc23c075788

Provenance: helper lemma. folklore

For any finite additive commutative group G, any sequence σ : Fin n → G, and any natural numbers m and j with m < j, the number of elements g ∈ G visited exactly j times among the prefix sums ∑_{i < k} σ(i) for k ∈ {1, ..., m} is zero.
-/

/-- Support bound on visit counts: in m steps, no element can be visited more than m times, so the visit histogram H_j vanishes for all j > m. -/
theorem lev_visit_histogram_support_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (σ : Fin n → G) (m : ℕ) (j : ℕ) (hj : m < j) :
    (Finset.univ.filter (fun g : G =>
      ((Finset.Icc 1 m).filter (fun k =>
        (∑ i ∈ Finset.filter (fun (i : Fin n) => (i : ℕ) < k) Finset.univ, σ i) = g)).card = j)).card = 0 := by
  rw [Finset.card_eq_zero]
  rw [Finset.filter_eq_empty_iff]
  intro g _
  have hsub : ((Finset.Icc 1 m).filter (fun k =>
        (∑ i ∈ Finset.filter (fun (i : Fin n) => (i : ℕ) < k) Finset.univ, σ i) = g)) ⊆ Finset.Icc 1 m :=
    Finset.filter_subset _ _
  have hle : ((Finset.Icc 1 m).filter (fun k =>
        (∑ i ∈ Finset.filter (fun (i : Fin n) => (i : ℕ) < k) Finset.univ, σ i) = g)).card ≤ m := by
    calc
      _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp [Nat.card_Icc]
  omega
