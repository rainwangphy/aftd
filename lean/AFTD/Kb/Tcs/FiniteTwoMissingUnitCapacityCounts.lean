import AFTD.Prelude

/-!
# finite_two_missing_unit_capacity_counts

Topic: graphs   Node: 372eace711a1

Provenance: helper lemma. Finite counting step in the maximal-block route for Conjecture 4.5 of arXiv:2611.06275.

If a finite set has two specified empty sites, every other site has capacity one, and the total count is the number of sites minus two, then each other site contains exactly one.
-/

open Finset

theorem finite_two_missing_unit_capacity_counts {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (ne : a ≠ b) (Q : α → ℕ)
    (za : Q a=0) (zb : Q b=0) (upper : ∀ x, Q x ≤ 1)
    (total : (∑ x, Q x)+2=Fintype.card α) :
    ∀ x, Q x=if x=a ∨ x=b then 0 else 1 := by
  classical
  let U : Finset α := univ \ {a,b}
  let W (x : α) := if x∈U then 1 else 0
  have cardU : U.card+2=Fintype.card α := by
    have h := card_sdiff_add_card_eq_card (subset_univ ({a,b}:Finset α))
    simpa [U,ne] using h
  have sumW : (∑ x, W x)=U.card := by
    simp [W,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (subset_univ U)]
  have bound : ∀ x∈(univ : Finset α), Q x ≤ W x := by
    intro x _
    by_cases h : x∈U
    · simpa [W,h] using upper x
    · have eq : x=a ∨ x=b := by
        by_cases xa : x=a
        · exact Or.inl xa
        · right
          by_contra xb
          apply h
          simp [U,xa,xb]
      rcases eq with rfl|rfl <;> simp [W,h,za,zb]
  have equal : (∑ x, Q x)=(∑ x, W x) := by rw [sumW]; omega
  have each := (sum_eq_sum_iff_of_le bound).mp equal
  intro x
  have h := each x (mem_univ x)
  by_cases xa : x=a
  · subst x; simp [za]
  by_cases xb : x=b
  · subst x; simp [zb]
  · simpa [W,U,xa,xb] using h
