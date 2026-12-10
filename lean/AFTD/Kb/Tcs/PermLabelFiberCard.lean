import AFTD.Prelude

/-!
# perm_label_fiber_card

Topic: combinatorics   Node: 851c46b1002b

Provenance: helper lemma. Permutation-completion factor for the one-extra orbit-rank route to arXiv:2612.02091v1, Conjecture 4.4 (fixed_core_unique_pair_anchor_subset_identity and the related one-extra-record statements): with three labels (first pair, positions up to j, the rest) it gives 2*(j-1)!*(q-j)!.

Let α and ι be finite types with decidable equality and f, g two maps from α to ι whose fibres over every label have the same number of elements. Then the number of permutations p of α with f(p x) = g x for all x equals the product over all labels i of the factorial of the number of elements a with f a = i.
-/

theorem perm_label_fiber_card {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (f g : α → ι)
    (h : ∀ i, ((Finset.univ : Finset α).filter fun a => f a = i).card =
      ((Finset.univ : Finset α).filter fun a => g a = i).card) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter fun p => ∀ x, f (p x) = g x).card =
      ∏ i, (((Finset.univ : Finset α).filter fun a => f a = i).card).factorial := by
  classical
  let E : ∀ t : ι, {v // g v = t} ≃ {v // f v = t} := fun t =>
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using (h t).symm)
  let σ : Equiv.Perm α := Equiv.ofFiberEquiv E
  have hσ : ∀ v, f (σ v) = g v := Equiv.ofFiberEquiv_map E
  have key := DomMulAct.stabilizer_card f
  simp only [Fintype.card_subtype] at key
  rw [← key]
  refine Finset.card_bij (fun p _ => p * σ⁻¹) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    funext x
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [hp, ← hσ]; simp
  · intro p _ p' _ hpp
    exact mul_right_cancel hpp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨p * σ, ?_, by simp [mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x
    have := congrFun hp (σ x)
    simp only [Function.comp_apply] at this
    rw [Equiv.Perm.mul_apply, this, hσ]
