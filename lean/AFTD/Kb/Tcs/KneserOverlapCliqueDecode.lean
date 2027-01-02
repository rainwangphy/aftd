import AFTD.Prelude

/-!
# kneser_overlap_clique_decode

Topic: combinatorics   Node: b0e9e1edcbcd

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two cross-intersecting families in the single-prefix matching test. The prefix test is an auxiliary question of this campaign.

Assume the prefix energy bound b. For nonnegative integer labels f,g on the k-slice satisfying 2f+g≤2 and pair sums at most 1 and 2 respectively across every disjointness edge, the total of 2f+g is at most the size of the slice plus b.
-/

open Finset in
theorem kneser_overlap_clique_decode {k s b : ℕ} :
    let K := (range (2*k+s)).powersetCard k
    (∀ H X : Finset (Finset ℕ), H ⊆ K → X ⊆ K →
      (∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B) → Disjoint H X →
      H.card + X.card ≤ ((K \ H).filter fun A => ∃ B ∈ X, Disjoint B A).card + b) →
    ∀ f g : Finset ℕ → ℕ, (∀ A ∈ K, 2*f A + g A ≤ 2) →
      (∀ A ∈ K, ∀ B ∈ K, Disjoint A B → f A + f B ≤ 1 ∧ g A + g B ≤ 2) →
      (∑ A ∈ K, (2*f A + g A)) ≤ K.card + b := by
  classical
  intro K hyp f g cap edge
  let H := K.filter fun A => f A = 1
  let X := K.filter fun A => g A = 2
  let Y := (K \ H).filter fun A => ∃ B ∈ X, Disjoint B A
  have uh : H ⊆ K := filter_subset _ _
  have ux : X ⊆ K := filter_subset _ _
  have uy : Y ⊆ K := fun _ a => (mem_sdiff.mp (mem_filter.mp a).1).1
  have ih : ∀ A ∈ H, ∀ B ∈ H, ¬Disjoint A B := by
    intro A a B b d
    have u : f A = 1 := (mem_filter.mp a).2
    have v : f B = 1 := (mem_filter.mp b).2
    have w := (edge A (uh a) B (uh b) d).1
    omega
  have hx : Disjoint H X := by
    apply Finset.disjoint_left.mpr
    intro A a x
    have u : f A = 1 := (mem_filter.mp a).2
    have v : g A = 2 := (mem_filter.mp x).2
    have w := cap A (uh a)
    omega
  have bound : H.card + X.card ≤ Y.card + b := hyp H X uh ux ih hx
  have count (S : Finset (Finset ℕ)) (sub : S ⊆ K) :
      (∑ A ∈ K, if A ∈ S then 1 else 0) = S.card := by
    have e : K.filter (fun A => A ∈ S) = S := by
      ext A
      rw [mem_filter]
      exact ⟨And.right, fun a => ⟨sub a,a⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]
  have point (A) (a : A ∈ K) :
      2*f A + g A + (if A ∈ Y then 1 else 0) ≤
        1 + (if A ∈ H then 1 else 0) + (if A ∈ X then 1 else 0) := by
    have u : f A = 1 → A ∈ H := fun e => mem_filter.mpr ⟨a,e⟩
    have v : g A = 2 → A ∈ X := fun e => mem_filter.mpr ⟨a,e⟩
    have w := cap A a
    by_cases y : A ∈ Y
    · obtain ⟨r,B,x,d⟩ := mem_filter.mp y
      have nh : A ∉ H := (mem_sdiff.mp r).2
      have m : g B = 2 := (mem_filter.mp x).2
      have p := (edge B (ux x) A a d).2
      have h := mt u nh
      split_ifs <;> omega
    · rw [if_neg y]
      by_cases e : f A = 1
      · rw [if_pos (u e)]
        omega
      by_cases l : g A = 2
      · rw [if_pos (v l)]
        omega
      omega
  have total := sum_le_sum (s := K) point
  simp only [sum_add_distrib, count H uh, count X ux, count Y uy,
    sum_const, smul_eq_mul, mul_one] at total ⊢
  omega
