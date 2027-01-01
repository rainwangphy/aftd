import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.NotUlamNoDropProjectionSum

/-!
# not_ulam_projection_assignment_cover

Topic: combinatorics   Node: 713b70d46acc

Provenance: helper lemma. IN-3659, OP-4544. Strengthening of the averaging route toward Conjecture 1 of arXiv:2403.02276. Experiments 97061, 97115 and 97116. Keeping one assignment per row gives the non-strict bound. One extra occurrence in the no-drop case suffices for equality rigidity.

It is false that the following holds for all parameters. Let 0<d≤n. For every family F of permutations of n symbols of Ulam diameter at most d there is a cover by subfamilies indexed by the n symbols. At each symbol the assigned permutations have distinct restrictions after deleting that symbol, with pairwise distances at most d−1. If d+2<n, F is inclusion-maximal and every one-symbol deletion leaves a pair at distance d, the cover can be chosen with a member of F assigned to two different symbols.
-/

open UBound Finset

theorem not_ulam_projection_assignment_cover :
    ¬ (∀ (n d : ℕ) (hd : 0 < d) (dn : d ≤ n)
    (F : Fam n) (anti : Anti F d), ∃ G : Fin n → Fam n, (∀ x, G x ⊆ F) ∧ (∀ i ∈ F, ∃ x, i ∈ G x) ∧
      (∀ x, ∀ i ∈ G x, ∀ j ∈ G x, i ≠ j →
        0 < UBound.dist i j (univ \ {x}) ∧ UBound.dist i j (univ \ {x}) < d) ∧
      (d+2 < n → (∀ i ∉ F, ¬ Anti (insert i F) d) →
        (∀ x : Fin n, ∃ i ∈ F, ∃ j ∈ F, UBound.dist i j (univ \ {x}) = d) →
        ∃ x y : Fin n, x ≠ y ∧ ∃ i ∈ G x, i ∈ G y)) := by
  intro h
  apply not_ulam_no_drop_projection_sum
  intro n d hd hn F hf mx nd
  obtain ⟨G,sub,cover,good,extra⟩ := h n d hd (by omega) F hf
  obtain ⟨x,y,ne,i,hx,hy⟩ := extra hn mx nd
  refine ⟨G,?_,fun z => ⟨sub z,good z⟩⟩
  let r (w : Word n) := univ.filter fun z => w ∈ G z
  have eq : (∑ w ∈ F, (r w).card) = ∑ z, (G z).card := by
    simp only [r,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← card_filter]
    exact congrArg Finset.card (by ext a; simp only [mem_filter]; exact
      ⟨fun h => h.2,fun h => ⟨sub z h,h⟩⟩)
  rw [← eq,card_eq_sum_ones]
  apply sum_lt_sum
  · intro w hw
    obtain ⟨z,hz⟩ := cover w hw
    exact card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  · exact ⟨i,sub x hx,one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,y,
      mem_filter.mpr ⟨mem_univ _,hy⟩,ne⟩⟩
