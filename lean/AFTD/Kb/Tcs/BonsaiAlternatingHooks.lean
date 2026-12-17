import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiHookMoment

/-!
# bonsai_alternating_hooks

Topic: combinatorics   Node: aae9440a2f87

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Proposition 6.11, Corollary 7.7. Direct cancellation on samples for the expected record count.

For an ancestor order on Fin n, the sum of hook moments from k = 0 to n with signs (−1)^(k+1) equals the sum over all vertices of the reciprocal number of inclusive ancestors.
-/

theorem bonsai_alternating_hooks {n : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) :
    ∑ k ∈ Finset.range (n+1), (-1:ℚ)^(k+1) * bonsai_hook_moment A k =
      ∑ u : Fin n, (1:ℚ) / ({x : Fin n | A x u}.ncard : ℚ) := by
  classical
  let U (S : Finset (Fin n)) : Set (Fin n) := {z | ∃ v ∈ S, A z v}
  let f (u : Fin n) (S : Finset (Fin n)) : ℚ :=
    if ∀ v ∈ S, A u v then (-1:ℚ)^(S.card+1) / ((U S).ncard:ℚ) else 0
  have ht : (∑ k ∈ Finset.range (n+1), (-1:ℚ)^(k+1)*bonsai_hook_moment A k) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∑ u : Fin n, f u S := by
    rw [Finset.sum_powerset,Finset.card_univ,Fintype.card_fin]
    refine Finset.sum_congr rfl ?_
    intro k _
    unfold bonsai_hook_moment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S hS
    have he : {u : Fin n | ∀ v ∈ S, A u v} =
        ((Finset.univ.filter (fun u => ∀ v ∈ S, A u v)) : Set (Fin n)) := by ext; simp
    unfold f
    rw [he,Set.ncard_coe_finset,(Finset.mem_powersetCard.mp hS).2,
      ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    unfold U
    ring
  rw [ht,Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro u _
  let V := (Finset.univ : Finset (Fin n)).erase u
  have hi : insert u V = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have nu : u ∉ V := Finset.notMem_erase _ _
  conv_lhs => rw [← hi,Finset.sum_powerset_insert nu,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset V))]
  · simp [f,U,hA.1]
  intro S hS hn
  have hv : u ∉ S := fun hu => nu (Finset.mem_powerset.mp hS hu)
  by_cases hh : ∀ v ∈ S, A u v
  · obtain ⟨v,hv'⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have he : U (insert u S) = U S := by
      ext z
      constructor
      · rintro ⟨w,hw,ha⟩
        rcases Finset.mem_insert.mp hw with rfl|h
        · exact ⟨v,hv',hA.2.2.1 _ _ _ ha (hh v hv')⟩
        exact ⟨w,h,ha⟩
      · rintro ⟨w,hw,ha⟩
        exact ⟨w,Finset.mem_insert_of_mem hw,ha⟩
    have h' : ∀ w ∈ insert u S, A u w := by simpa [hA.1] using hh
    unfold f
    rw [if_pos hh,if_pos h',he,Finset.card_insert_of_notMem hv,pow_succ (-1:ℚ) (S.card+1)]
    ring
  · have h' : ¬ ∀ w ∈ insert u S, A u w :=
      fun h => hh (fun v hv => h v (Finset.mem_insert_of_mem hv))
    simp only [f,if_neg hh,if_neg h',add_zero]
