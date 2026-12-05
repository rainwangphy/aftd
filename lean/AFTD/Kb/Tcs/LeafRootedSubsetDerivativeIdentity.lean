import AFTD.Prelude

/-!
# leaf_rooted_subset_derivative_identity

Topic: combinatorics   Node: 3fa856d27d42

Provenance: helper lemma. Finite-subset derivative reduction for a mixed-cherry lifting route related to arXiv:2612.02091v1, Conjecture 4.4.

If adjoining a distinguished element to a nonempty subset increases a given size by one, the weighted sum of all nonempty subsets equals a simple expression in the rooted subset sum and its formal derivative, after multiplying by the size variable.
-/

open Finset in
theorem leaf_rooted_subset_derivative_identity {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (i : α) (h : Finset α → ℕ)
    (hincr : ∀ S : Finset α, i ∉ S → S.Nonempty → h (insert i S) = h S + 1)
    (y z : R) :
    let F : R := ∑ S ∈ (univ.erase i).powerset, y^S.card * z^(h (insert i S))
    let D : R := ∑ S ∈ (univ.erase i).powerset,
      if S.Nonempty then (S.card : R) * y^(S.card-1) * z^(h (insert i S)) else 0
    let M : R := ∑ T ∈ (univ : Finset α).powerset,
      if T.Nonempty then (T.card : R) * y^(T.card-1) * z^(h T) else 0
    z*M = z*F + (z*y+1)*D := by
  intro F D M
  have hi : i ∉ univ.erase i := notMem_erase i univ
  have huniv : (univ : Finset α) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  have hM_split : M = (∑ S ∈ (univ.erase i).powerset,
      if S.Nonempty then (S.card : R) * y^(S.card-1) * z^(h S) else 0) +
    (∑ S ∈ (univ.erase i).powerset,
      if (insert i S).Nonempty then ((insert i S).card : R) * y^((insert i S).card-1) * z^(h (insert i S)) else 0) := by
    change (∑ T ∈ (univ : Finset α).powerset, _) = _
    nth_rw 1 [huniv]
    exact sum_powerset_insert hi _
  have hnotmem : ∀ S ∈ (univ.erase i).powerset, i ∉ S := by
    intro S hS
    rw [mem_powerset] at hS
    intro hiS
    exact hi (hS hiS)
  have hzM0 : z * (∑ S ∈ (univ.erase i).powerset,
      if S.Nonempty then (S.card : R) * y^(S.card-1) * z^(h S) else 0) = D := by
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    split_ifs with hne
    · rw [hincr S (hnotmem S hS) hne, pow_succ]
      ring
    · rw [mul_zero]
  have hM1_term : ∀ S ∈ (univ.erase i).powerset,
      (if (insert i S).Nonempty then ((insert i S).card : R) * y^((insert i S).card-1) * z^(h (insert i S)) else 0) =
      y^S.card * z^(h (insert i S)) + (S.card : R) * y^S.card * z^(h (insert i S)) := by
    intro S hS
    have hne : (insert i S).Nonempty := insert_nonempty i S
    rw [if_pos hne, card_insert_of_notMem (hnotmem S hS)]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hyD_term : ∀ S ∈ (univ.erase i).powerset,
      (S.card : R) * y^S.card * z^(h (insert i S)) =
      y * (if S.Nonempty then (S.card : R) * y^(S.card-1) * z^(h (insert i S)) else 0) := by
    intro S hS
    split_ifs with hne
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nonempty.card_pos hne |>.ne')
      rw [hk]
      simp only [Nat.succ_sub_one]
      rw [pow_succ' y k]
      ring
    · have : S.card = 0 := by
        rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, card_empty]
      simp [this]
  have hM1 : (∑ S ∈ (univ.erase i).powerset,
      if (insert i S).Nonempty then ((insert i S).card : R) * y^((insert i S).card-1) * z^(h (insert i S)) else 0) =
      F + y * D := by
    rw [sum_congr rfl hM1_term, sum_add_distrib]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl hyD_term
  calc
    z * M = z * ((∑ S ∈ (univ.erase i).powerset,
        if S.Nonempty then (S.card : R) * y^(S.card-1) * z^(h S) else 0) +
      (∑ S ∈ (univ.erase i).powerset,
        if (insert i S).Nonempty then ((insert i S).card : R) * y^((insert i S).card-1) * z^(h (insert i S)) else 0)) := by rw [hM_split]
    _ = z * (∑ S ∈ (univ.erase i).powerset,
        if S.Nonempty then (S.card : R) * y^(S.card-1) * z^(h S) else 0) +
        z * (∑ S ∈ (univ.erase i).powerset,
        if (insert i S).Nonempty then ((insert i S).card : R) * y^((insert i S).card-1) * z^(h (insert i S)) else 0) := mul_add z _ _
    _ = D + z * (F + y * D) := by rw [hzM0, hM1]
    _ = z * F + (z * y + 1) * D := by ring
