import AFTD.Prelude

/-!
# kneser_overlap_shadow_weights

Topic: combinatorics   Node: b4efac38e324

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. One marked color against arbitrary cross-intersecting tail sections. Experiments 94703 and 94723.

Let M,k,r be natural numbers with r positive and M+r=2k. Suppose X,Y are finite families of finite sets of natural numbers of sizes at most M. Let x(j), y(j) count their members of rank j. Write v(j)=binomial(r−1,k−j) when j≤k and zero otherwise, and z(j)=binomial(r−1,k−j−1) when j<k and zero otherwise. The rational difference between the sum of v(|A|) over X and the sum of z(|B|) over Y equals the sum of v(j)(x(j)−y(M−j)) over natural j≤M.
-/

open Finset in
theorem kneser_overlap_shadow_weights {M k r : ℕ} (hr : 0 < r)
    (size : M+r = 2*k) (X Y : Finset (Finset ℕ))
    (hx : ∀ A ∈ X, A.card ≤ M) (hy : ∀ A ∈ Y, A.card ≤ M) :
    let v (j) := if j ≤ k then (r-1).choose (k-j) else 0
    let z (j) := if j < k then (r-1).choose (k-j-1) else 0
    let x (j) := (X.filter fun A => A.card = j).card
    let y (j) := (Y.filter fun A => A.card = j).card
    ((∑ A ∈ X, v A.card : ℕ) : ℚ) - ((∑ B ∈ Y, z B.card : ℕ) : ℚ) =
      ∑ j ∈ range (M+1), (v j : ℚ) * ((x j : ℚ) - y (M-j)) := by
  intro v z x y
  have flip (j : ℕ) (hj : j ≤ M) : v j = z (M-j) := by
    unfold v z
    split <;> split
    · apply Nat.choose_symm_of_eq_add
      omega
    · exact Nat.choose_eq_zero_of_lt (by omega)
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    · rfl
  have group (D : Finset (Finset ℕ)) (h : ∀ A ∈ D, A.card ≤ M) (f : ℕ → ℕ) :
      (∑ A ∈ D, f A.card) = ∑ j ∈ range (M+1),
        f j * (D.filter fun A => A.card = j).card := by
    have sub : (D : Set (Finset ℕ)).MapsTo card (range (M+1)) :=
      fun A a => mem_range.mpr (Nat.lt_succ_of_le (h A a))
    rw [← sum_fiberwise_of_maps_to sub]
    apply sum_congr rfl
    intro j _
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun A a => by rw [(mem_filter.mp a).2]
  rw [group X hx,group Y hy,← sum_range_reflect (fun j => z j * y j) (M+1)]
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have le := mem_range.mp hj
  unfold x
  rw [← flip j (by omega),mul_sub]
