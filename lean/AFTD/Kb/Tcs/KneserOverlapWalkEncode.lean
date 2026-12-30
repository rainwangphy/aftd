import AFTD.Prelude

/-!
# kneser_overlap_walk_encode

Topic: combinatorics   Node: 7b993bc4781b

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Encode a finite set T of natural numbers as the integer walk P(T,t)=2|T∩[0,t)|−t. Its t-th increment is positive one at a member and negative one otherwise. The walk determines T. Every unit walk from zero up to time N continuing with all down steps comes from a subset of [0,N).
-/

open Finset in
theorem kneser_overlap_walk_encode (N : ℕ) :
    let P (T : Finset ℕ) (t : ℕ) := 2*((T ∩ range t).card : ℤ) - t
    (∀ T, P T 0 = 0 ∧ ∀ t, P T (t+1) = P T t + (if t ∈ T then 1 else -1)) ∧
    (∀ T U, P T = P U → T = U) ∧
    (∀ v : ℕ → ℤ, v 0 = 0 → (∀ t < N, v (t+1) = v t+1 ∨ v (t+1) = v t-1) →
      (∀ t ≥ N, v t = v N - ((t : ℤ) - N)) → ∃ T ⊆ range N, P T = v) := by
  intro P
  have step (T : Finset ℕ) (t : ℕ) : P T (t+1) = P T t + (if t ∈ T then 1 else -1) := by
    unfold P
    rw [range_add_one]
    by_cases ht : t ∈ T
    · have eq : T ∩ insert t (range t) = insert t (T ∩ range t) := by
        ext z
        by_cases e : z = t
        · simp [e,ht]
        simp [e]
      rw [eq,card_insert_of_notMem (by simp),if_pos ht]
      omega
    · have eq : T ∩ insert t (range t) = T ∩ range t := by
        ext z
        by_cases e : z = t
        · simp [e,ht]
        simp [e]
      rw [eq,if_neg ht]
      omega
  refine ⟨fun T => ⟨by simp [P],step T⟩,?_,?_⟩
  · intro T U e
    ext t
    have h := step T t
    rw [e] at h
    have := step U t
    split_ifs at h this <;> first | tauto | omega
  intro v vz vs ve
  let T := (range N).filter fun t => v (t+1) = v t+1
  refine ⟨T,filter_subset _ _,?_⟩
  funext t
  induction t with
  | zero => simp [P,vz]
  | succ t ih =>
    rw [step,ih]
    by_cases lt : t < N
    · have := vs t lt
      simp only [T,mem_filter,mem_range]
      split <;> omega
    have no : t ∉ T := fun h => lt (mem_range.mp (mem_filter.mp h).1)
    rw [if_neg no,ve t (by omega),ve (t+1) (by omega)]
    omega
