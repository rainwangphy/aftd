import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet

/-!
# is_difference_set_univ

Topic: combinatorics   Node: b982632f0aa5

Provenance: helper lemma. folklore

In any finite additive abelian group G, the universal set univ is a difference set with parameters (v, k, λ) = (|G|, |G|, |G|).
-/

open Classical in
/-- In any finite abelian group G, the entire group is a (|G|, |G|, |G|)-difference set. -/
theorem is_difference_set_univ (G : Type*) [AddCommGroup G] [Fintype G] :
    is_difference_set (Finset.univ : Finset G) (Fintype.card G) (Fintype.card G) (Fintype.card G) := by
  refine ⟨rfl, by simp, ?_⟩
  intro g hg
  have hcard : ({p ∈ (Finset.univ : Finset G) ×ˢ (Finset.univ : Finset G) | p.1 - p.2 = g}).card
      = (Finset.univ : Finset G).card := by
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp; simp
    · intro p hp q hq heq
      simp only [Finset.mem_filter] at hp hq
      have hp2 : p.2 = p.1 - g := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact (sub_eq_iff_eq_add.mp hp.2).symm
      have hq2 : q.2 = q.1 - g := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact (sub_eq_iff_eq_add.mp hq.2).symm
      exact Prod.ext heq (by rw [hp2, hq2, heq])
    · intro b hb
      refine ⟨(b, b - g), ?_, rfl⟩
      simp
  rw [hcard]
  simp
