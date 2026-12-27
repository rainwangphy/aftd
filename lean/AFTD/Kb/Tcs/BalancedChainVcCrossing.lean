import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_vc_crossing

Topic: combinatorics   Node: 92381f328ddc

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Suppose disjoint chunks of size t cover at least half of n labels and each lies in one cell of P. If 8l times the total minority count of S over P is at most n, then 2l times the number of ordered pairs from the same chunk disagreeing on S is at most the total number of such ordered pairs.
-/

open Finset in
theorem balanced_chain_vc_crossing {n m t l : ℕ} (B : Fin m → Fin t → Fin n)
    (hi : Function.Injective (fun z : Fin m × Fin t => B z.1 z.2))
    (hn : n ≤ 2*(m*t)) (P : Finset (Finset (Fin n)))
    (sub : ∀ i, ∃ A ∈ P, ∀ j, B i j ∈ A)
    (S : Finset (Fin n)) (minor : 8*l*(∑ A ∈ P, min (A ∩ S).card (A \ S).card) ≤ n) :
    2*l*(univ.filter (fun q : (Fin m × Fin t) × Fin t =>
      ¬ (B q.1.1 q.1.2 ∈ S ↔ B q.1.1 q.2 ∈ S))).card ≤ m*t*t := by
  classical
  let small := fun A : Finset (Fin n) =>
    if (A ∩ S).card ≤ (A \ S).card then A ∩ S else A \ S
  let D := P.biUnion small
  have d : 8*l*D.card ≤ n := by
    apply le_trans _ minor
    apply Nat.mul_le_mul_left
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro A _
    dsimp only [small]
    split <;> omega
  let X := univ.filter (fun q : (Fin m × Fin t) × Fin t => B q.1.1 q.1.2 ∈ D)
  let Y := univ.filter (fun q : (Fin m × Fin t) × Fin t => B q.1.1 q.2 ∈ D)
  have a : X.card ≤ D.card * t := by
    rw [show D.card * t = (D ×ˢ (univ : Finset (Fin t))).card by simp]
    apply card_le_card_of_injOn (fun q => (B q.1.1 q.1.2,q.2))
    · exact fun _ h => mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
    · intro q _ p _ h
      exact Prod.ext (hi (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have b : Y.card ≤ X.card := by
    apply card_le_card_of_injOn (fun q => ((q.1.1,q.2),q.1.2))
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · rintro ⟨⟨i,x⟩,y⟩ _ ⟨⟨j,z⟩,w⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have bd : 2*l*(X ∪ Y).card ≤ m*t*t := by
    have le := card_union_le X Y
    have h : (X ∪ Y).card ≤ 2*(D.card*t) := by omega
    calc
      _ ≤ 2*l*(2*(D.card*t)) := Nat.mul_le_mul_left _ h
      _ ≤ m*t*t := by nlinarith only [Nat.mul_le_mul_right t (d.trans hn)]
  apply le_trans _ bd
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro q h
  have hne := (mem_filter.mp h).2
  obtain ⟨A,ha,g⟩ := sub q.1.1
  suffices B q.1.1 q.1.2 ∈ small A ∨ B q.1.1 q.2 ∈ small A by
    exact this.elim (fun hx => mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _,mem_biUnion.mpr ⟨A,ha,hx⟩⟩)) (fun hy => mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,mem_biUnion.mpr ⟨A,ha,hy⟩⟩))
  dsimp only [small]
  split <;> simp only [mem_inter,mem_sdiff,g,true_and] <;> tauto
