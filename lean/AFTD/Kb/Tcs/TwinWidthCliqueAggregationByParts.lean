import AFTD.Prelude
import AFTD.Kb.Tcs.TwinWidthContraction
import AFTD.Kb.Tcs.TwinWidthRedNeighbors
import AFTD.Kb.Tcs.IsCliqueAggregator

/-!
# twin_width_clique_aggregation_by_parts

Topic: algorithms   Node: 464c0d17b71c

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Sufficient density criterion for the search for a covering family in Open Question 10.

Let C witness twin-width at most k for a simple graph G on Fin n. Suppose a list L of vertex subsets covers all cliques by containment. Fix a real ε. For each S in L suppose there are a stage i and a natural b such that each part at i meets S in at most b vertices, every two distinct parts meeting S have some edge of G between them, and (k+1)b ≤ 1 + ε(|S|−1). Then L is an ε-aggregator for G.
-/

theorem twin_width_clique_aggregation_by_parts {n k : ℕ} {G : SimpleGraph (Fin n)}
    {C : Fin n → Fin n → Fin n} {ε : ℝ} {L : List (Finset (Fin n))}
    (hw : twin_width_contraction G C k)
    (cover : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → ∃ S ∈ L, K ⊆ S)
    (parts : ∀ S ∈ L, ∃ (i : Fin n) (b : ℕ),
      (∀ a, (S.filter (fun x => C i x = a)).card ≤ b) ∧
      (∀ x ∈ S, ∀ y ∈ S, C i x ≠ C i y →
        ∃ u v, C i u = C i x ∧ C i v = C i y ∧ G.Adj u v) ∧
      ((k : ℝ)+1)*b ≤ 1 + ε*(S.card - 1 : ℝ)) :
    is_clique_aggregator G ε L := by
  classical
  refine ⟨?_,cover⟩
  intro S hS
  obtain ⟨i,b,small,cross,scale⟩ := parts S hS
  have row (x : Fin n) (hx : x ∈ S) :
      (1-ε)*(S.card-1 : ℝ) ≤ ((S.filter (G.Adj x)).card : ℝ) := by
    let R := insert (C i x) (twin_width_red_neighbors G (C i) (C i x))
    let F := fun a => S.filter fun y => C i y = a
    have cap : R.card ≤ k+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hw.2.2 i (C i x)) 1)
    have sub : S.filter (fun y => ¬ G.Adj x y) ⊆ R.biUnion F := by
      intro y hy
      obtain ⟨hy,non⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_biUnion.mpr ⟨C i y,?_,Finset.mem_filter.mpr ⟨hy,rfl⟩⟩
      by_cases eq : C i y = C i x
      · exact Finset.mem_insert.mpr (Or.inl eq)
      refine Finset.mem_insert.mpr (Or.inr ?_)
      unfold twin_width_red_neighbors
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,cross x hx y hy (Ne.symm eq),
        x,y,rfl,rfl,non⟩
    have bound : (S.filter (fun y => ¬ G.Adj x y)).card ≤ (k+1)*b := by
      calc
        _ ≤ (R.biUnion F).card := Finset.card_le_card sub
        _ ≤ ∑ a ∈ R, (F a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ R, b := Finset.sum_le_sum (fun a _ => small a)
        _ = R.card*b := by simp
        _ ≤ (k+1)*b := Nat.mul_le_mul_right b cap
    have total := Finset.card_filter_add_card_filter_not (s:=S) (G.Adj x)
    have e : (S.card : ℝ) ≤ ((S.filter (G.Adj x)).card : ℝ) + ((k : ℝ)+1)*b := by
      exact_mod_cast total.ge.trans (Nat.add_le_add_left bound _)
    linarith
  calc
    _ = ∑ _x ∈ S, (1-ε)*(S.card-1 : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum row
