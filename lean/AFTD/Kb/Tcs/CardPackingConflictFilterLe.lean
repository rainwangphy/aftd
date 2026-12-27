import AFTD.Prelude

/-!
# card_packing_conflict_filter_le

Topic: graphs   Node: b57006afd2db

Provenance: helper lemma. arXiv:2612.40011, Section 2 (Step 1 of Lemma 3)

Let A and B be finite types, G_A a simple graph on A, G_B a simple graph on B, f : A ≃ B an equivalence, and i ∈ A. The number of vertices i' ∈ A such that i' = i, or i and i' are adjacent in G_A, or there exists a neighbor a of i in G_A such that f(a) is adjacent to f(i') in G_B, is at most 1 + G_A.maxDegree + G_A.maxDegree * G_B.maxDegree.
-/

open scoped Classical in
/-- The number of vertices conflicting with a given vertex under an equivalence is bounded by 1 + Δ_A + Δ_A * Δ_B. -/
theorem card_packing_conflict_filter_le {A B : Type*} [Fintype A] [Fintype B]
    (GA : SimpleGraph A) (GB : SimpleGraph B)
    (f : A ≃ B) (i : A) :
    (Finset.univ.filter (fun i' : A =>
      i' = i ∨ GA.Adj i i' ∨ ∃ a : A, GA.Adj i a ∧ GB.Adj (f a) (f i'))).card ≤
      1 + GA.maxDegree + GA.maxDegree * GB.maxDegree := by
  classical
  let N : Finset A := GA.neighborFinset i
  let T : Finset A :=
    N.biUnion (fun a => Finset.univ.filter (fun i' : A => GB.Adj (f a) (f i')))
  let U : Finset A := insert i (N ∪ T)
  have hsub : (Finset.univ.filter (fun i' : A =>
      i' = i ∨ GA.Adj i i' ∨ ∃ a : A, GA.Adj i a ∧ GB.Adj (f a) (f i'))) ⊆ U := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | hix | ⟨a, hia, hfax⟩
    · simp [U]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_union_left T (by simpa [N] using hix)
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right N
      rw [Finset.mem_biUnion]
      refine ⟨a, by simpa [N] using hia, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hfax
  have hfilter_le : ∀ a : A,
      (Finset.univ.filter (fun x : A => GB.Adj (f a) (f x))).card ≤ GB.maxDegree := by
    intro a
    have hcard : (Finset.univ.filter (fun x : A => GB.Adj (f a) (f x))).card =
        (GB.neighborFinset (f a)).card := by
      refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simpa using hx
      · intro x _ y _ hxy
        exact f.injective hxy
      · intro b hb
        refine ⟨f.symm b, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hb
    calc
      (Finset.univ.filter (fun x : A => GB.Adj (f a) (f x))).card
          = (GB.neighborFinset (f a)).card := hcard
      _ = GB.degree (f a) := SimpleGraph.card_neighborFinset_eq_degree GB (f a)
      _ ≤ GB.maxDegree := SimpleGraph.degree_le_maxDegree GB (f a)
  have hT : T.card ≤ N.card * GB.maxDegree := by
    calc
      T.card ≤ ∑ a ∈ N,
          (Finset.univ.filter (fun x : A => GB.Adj (f a) (f x))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ N, GB.maxDegree := Finset.sum_le_sum (fun a _ => hfilter_le a)
      _ = N.card * GB.maxDegree := by simp [Finset.sum_const]
  have hN : N.card ≤ GA.maxDegree := by
    calc
      N.card = GA.degree i := by simp [N]
      _ ≤ GA.maxDegree := SimpleGraph.degree_le_maxDegree GA i
  have hU : U.card ≤ 1 + N.card + T.card := by
    calc
      U.card ≤ (N ∪ T).card + 1 := Finset.card_insert_le i (N ∪ T)
      _ ≤ N.card + T.card + 1 := by
        exact Nat.add_le_add_right (Finset.card_union_le N T) 1
      _ = 1 + N.card + T.card := by omega
  have hmul : N.card * GB.maxDegree ≤ GA.maxDegree * GB.maxDegree :=
    Nat.mul_le_mul_right GB.maxDegree hN
  calc
    (Finset.univ.filter (fun i' : A =>
      i' = i ∨ GA.Adj i i' ∨ ∃ a : A, GA.Adj i a ∧ GB.Adj (f a) (f i'))).card
        ≤ U.card := Finset.card_le_card hsub
    _ ≤ 1 + N.card + T.card := hU
    _ ≤ 1 + GA.maxDegree + GA.maxDegree * GB.maxDegree := by omega
