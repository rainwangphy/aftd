import AFTD.Prelude

/-!
# balanced_chain_degree_library

Topic: combinatorics   Node: 31daa1d03b50

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Every finite relation E has a library U of size at most twice the size of E divided by D+1. In any rectangle contained in E, each edge has at least one endpoint in U unless both sides of the rectangle have size at most D.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_degree_library {α : Type} [DecidableEq α]
    (E : Finset (α × α)) (D : ℕ) :
    ∃ U : Finset α, U.card * (D+1) ≤ 2*E.card ∧
      ∀ A B : Finset α, A ×ˢ B ⊆ E → ∀ a ∈ A, ∀ b ∈ B,
        a ∈ U ∨ b ∈ U ∨ (A.card ≤ D ∧ B.card ≤ D) := by
  let H (f : α × α → α) := (E.image f).filter
    (fun x => D+1 ≤ (E.filter (fun e => f e = x)).card)
  have bound (f : α × α → α) : (H f).card * (D+1) ≤ E.card := by
    calc
      _ = ∑ _x ∈ H f, (D+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ H f, (E.filter (fun e => f e = x)).card :=
        sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
      _ ≤ E.card := by
        rw [sum_card_fiberwise_eq_card_filter E (H f) f]
        exact card_filter_le _ _
  refine ⟨H Prod.fst ∪ H Prod.snd,?_,?_⟩
  · refine (Nat.mul_le_mul_right (D+1) (card_union_le _ _)).trans ?_
    rw [Nat.add_mul, two_mul]
    exact Nat.add_le_add (bound Prod.fst) (bound Prod.snd)
  intro A B full a ha b hb
  have he : (a,b) ∈ E := full (mem_product.mpr ⟨ha,hb⟩)
  by_cases smallB : B.card ≤ D
  · by_cases smallA : A.card ≤ D
    · exact .inr (.inr ⟨smallA,smallB⟩)
    have deg : A.card ≤ (E.filter (fun e => e.2 = b)).card := by
      apply card_le_card_of_injOn (fun x => (x,b))
      · intro x hx
        exact mem_filter.mpr ⟨full (mem_product.mpr ⟨hx,hb⟩),rfl⟩
      · intro x _ y _ eq
        exact congrArg Prod.fst eq
    exact .inr (.inl (mem_union_right _ (mem_filter.mpr
      ⟨mem_image_of_mem Prod.snd he,(Nat.lt_of_not_ge smallA).trans_le deg⟩)))
  have deg : B.card ≤ (E.filter (fun e => e.1 = a)).card := by
    apply card_le_card_of_injOn (fun y => (a,y))
    · intro y hy
      exact mem_filter.mpr ⟨full (mem_product.mpr ⟨ha,hy⟩),rfl⟩
    · intro x _ y _ eq
      exact congrArg Prod.snd eq
  exact .inl (mem_union_left _ (mem_filter.mpr
    ⟨mem_image_of_mem Prod.fst he,(Nat.lt_of_not_ge smallB).trans_le deg⟩))
