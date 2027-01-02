import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSumMatchingSliceLift

/-!
# not_max_sum_matching_diametral_balls_intersect

Topic: combinatorics   Node: 7b736a0ac253

Provenance: original. Related work: The second question in arXiv:2108.09795, Section 9.3 Problem 21, also arXiv:2506.13451 Open Problem 32 and arXiv:2612.49330 Section 1.1. The latter proves the normed plane case and reports the full maximum norm case. The aim is a counterexample for every dimension at least three. See experiments 102241, 102326 and 102418.

For all natural numbers n,d with 3 ≤ n ≤ d and all real R with n ≤ R < 2n−2, there exists a finite-dimensional real normed vector space E of dimension d with an injective map p from Fin n times Bool to E. For each i, pair (i,false) with (i,true). Each pair has length 2R. For every permutation of all labels the sum of the n distances in the permuted pairs is at most the original sum. No point lies within half of each original pair length of its midpoint. In fact every point has distance at least 2n−2 to some original midpoint. If d ≥ 2n−1 and n < R then every permutation for which at least one permuted pair has two different first indices gives a strictly smaller sum of distances than the original sum.
-/

theorem not_max_sum_matching_diametral_balls_intersect (n d : ℕ)
    (hn : 3 ≤ n) (hd : n ≤ d) (R : ℝ) (hr : (n : ℝ) ≤ R)
    (hR : R < 2 * (n : ℝ) - 2) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E), Module.finrank ℝ E = d ∧
      ∃ p : Fin n × Bool → E, Function.Injective p ∧
        (∀ i, ‖p (i,false) - p (i,true)‖ = 2 * R) ∧
        (∀ σ : Equiv.Perm (Fin n × Bool),
          (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) ≤
            ∑ i : Fin n, ‖p (i,false) - p (i,true)‖) ∧
        (¬ ∃ z : E, ∀ i : Fin n, ‖z - (1 / 2 : ℝ) • (p (i,false) + p (i,true))‖ ≤
          ‖p (i,false) - p (i,true)‖ / 2) ∧
        (∀ z : E, ∃ i, 2 * (n : ℝ) - 2 ≤ ‖z - (1 / 2 : ℝ) • (p (i,false) + p (i,true))‖) ∧
        (2 * n - 1 ≤ d → (n : ℝ) < R → ∀ σ : Equiv.Perm (Fin n × Bool),
          (∃ i, (σ (i,false)).1 ≠ (σ (i,true)).1) →
          (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) <
            ∑ i : Fin n, ‖p (i,false) - p (i,true)‖) := by
  let m := d + 1 - n
  have hm : 0 < m := by unfold m; omega
  let f : Fin n → Fin m := fun i => if h : n ≤ m then Fin.castLE h i else ⟨0,hm⟩
  obtain ⟨E,g,v,fd,dim,p,inj,len,diam,strict,far⟩ :=
    max_sum_matching_slice_lift n m hn f R hr
  have le (σ : Equiv.Perm (Fin n × Bool)) (i : Fin n) :
      ‖p (σ (i,false)) - p (σ (i,true))‖ ≤ ‖p (i,false) - p (i,true)‖ := by
    rw [len]
    exact diam _ _
  refine ⟨E,g,v,fd,dim.trans ?_,p,inj,len,fun σ => Finset.sum_le_sum
    (fun i _ => le σ i),?_,far,?_⟩
  · unfold m
    omega
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi⟩ := far z
    specialize hz i
    rw [len] at hz
    linarith
  · rintro big lt σ ⟨i,hi⟩
    apply Finset.sum_lt_sum (fun j _ => le σ j)
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [len]
    apply strict _ _ _ lt
    have nm : n ≤ m := by unfold m; omega
    intro e
    apply hi
    have a := congrArg Fin.val e
    simpa [f,nm,Fin.ext_iff] using a
