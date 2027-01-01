import AFTD.Prelude

/-!
# rank_pair_select_slots

Topic: social_choice   Node: ae3f4feda12a

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Component-preserving induction for binary X-rays, https://arxiv.org/pdf/2608.01442 §5. Reuses the protected-entry argument from rank_pair_connected_transfer.

Given two slots per row and a list G of desired labels, assume every set of labels occurs among row choices in at least as many rows as the number of its occurrences in G. Then G can be permuted to choose one available slot in each row.
-/

open Finset

theorem rank_pair_select_slots (n : ℕ) (A B G : Fin n → ℕ)
    (capacity : ∀ D : Finset ℕ,
      (∑ i, if G i ∈ D then (1 : ℤ) else 0) ≤
      ∑ i, if A i ∈ D ∨ B i ∈ D then (1 : ℤ) else 0) :
    ∃ P : Equiv.Perm (Fin n), ∀ i, G (P i) = A i ∨ G (P i) = B i := by
  classical
  let W (j : Fin n) := univ.filter (fun i => G j = A i ∨ G j = B i)
  have hi (S : Finset (Fin n)) : S.card ≤ (S.biUnion W).card := by
    let D := S.image G
    let T := univ.filter (fun i => G i ∈ D)
    have sub : S ⊆ T := fun i h => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ h⟩
    have eq : S.biUnion W = univ.filter (fun i => A i ∈ D ∨ B i ∈ D) := by
      ext i
      simp only [mem_biUnion,W,mem_filter,mem_univ,true_and,D,mem_image]
      aesop
    have h := capacity D
    rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at h
    rw [eq]
    exact le_trans (card_le_card sub) (by exact_mod_cast h)
  obtain ⟨f,inj,edge⟩ := (all_card_le_biUnion_card_iff_existsInjective' W).mp hi
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm,fun i => ?_⟩
  have h := (mem_filter.mp (edge (e.symm i))).2
  change G (e.symm i) = A (e (e.symm i)) ∨ G (e.symm i) = B (e (e.symm i)) at h
  simpa only [e.apply_symm_apply] using h
