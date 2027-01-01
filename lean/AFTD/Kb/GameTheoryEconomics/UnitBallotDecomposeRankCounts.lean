import AFTD.Prelude

/-!
# unit_ballot_decompose_rank_counts

Topic: social_choice   Node: 33d04e89f4a4

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. This is a helper for a construction by assigning one low slot and a pair of other slots to each candidate, counting opponents ranked below.

Every square matrix of natural numbers whose row sums and column sums are all k is the sum of k permutation matrices.
-/

open Finset in
theorem unit_ballot_decompose_rank_counts (n k : ℕ) (A : Fin n → Fin n → ℕ)
    (row : ∀ x, ∑ y, A x y = k) (col : ∀ y, ∑ x, A x y = k) :
    ∃ P : Fin k → Equiv.Perm (Fin n), ∀ x y, (∑ v, if P v x = y then 1 else 0) = A x y := by
  classical
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0,fun x y => ?_⟩
    have a := single_le_sum (f:=fun j => A x j) (fun _ _ => Nat.zero_le _) (mem_univ y)
    rw [row] at a
    simp [Nat.eq_zero_of_le_zero a]
  | succ k ih =>
    let F := fun x => univ.filter fun y => A x y ≠ 0
    have cond (S : Finset (Fin n)) : S.card ≤ (S.biUnion F).card := by
      have m (x : Fin n) : ∑ y ∈ F x, A x y = k+1 := by
        rw [← row x]
        apply sum_subset (filter_subset _ _)
        intro y _ no
        simpa [F] using no
      have r : ∑ x ∈ S, ∑ y ∈ F x, A x y = S.card * (k+1) := by simp [m]
      have c : ∑ x, ∑ y ∈ S.biUnion F, A x y = (S.biUnion F).card * (k+1) := by
        rw [sum_comm]; simp [col]
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      rw [← r,← c]
      apply le_trans _ (sum_le_sum_of_subset (subset_univ S))
      exact sum_le_sum fun x hx => sum_le_sum_of_subset (subset_biUnion_of_mem F hx)
    obtain ⟨g,hg,good⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp cond
    let p := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    let B := fun x y => A x y - (if p x = y then 1 else 0)
    have eq (x y) : (if p x = y then 1 else 0) + B x y = A x y := by
      unfold B
      split
      · rename_i e
        have u : A x (p x) ≠ 0 := (mem_filter.mp (good x)).2
        rw [e] at u
        omega
      · omega
    have rb (x) : ∑ y, B x y = k := by
      have h := row x
      have q := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun y _ => eq x y)
      rw [← q] at h
      rw [sum_add_distrib] at h
      simp at h
      omega
    have cb (y) : ∑ x, B x y = k := by
      have h := col y
      have r : ∑ x, (if p x = y then 1 else 0 : ℕ) = 1 := by
        rw [Equiv.sum_comp p (fun x => if x = y then (1 : ℕ) else 0)]; simp
      have q := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun x _ => eq x y)
      rw [sum_add_distrib,r,h] at q
      omega
    obtain ⟨P,hP⟩ := ih B rb cb
    refine ⟨Fin.cons p P, fun x y => ?_⟩
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero,Fin.cons_succ,hP] using eq x y
