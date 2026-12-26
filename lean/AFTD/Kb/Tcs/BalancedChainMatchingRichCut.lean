import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainRobustCut
import AFTD.Kb.Tcs.BalancedChainMatchingAvoid

/-!
# balanced_chain_matching_rich_cut

Topic: combinatorics   Node: 4a54cdb99afc

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

For a service cover as in balanced_chain_robust_cut with t at least two and universe size at most 8t, at least p/2 indices i have the following property for every m. If a family of m-edge matchings on the universe supplies, for each Y served by i, some matching with no pair contained in Y, it has size at least p/(2|I|) times (128/127)^m, where I is the index set.
-/

namespace BalancedChainDensity
open Finset

private theorem many {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {p t : ℕ} [Fact p.Prime] (U : Finset α) (hU : U.card = 2*(p+t))
    (I : Finset ι) (A : ι → Finset α) (k : ι → ℕ) (R : ι → Finset (Finset α))
    (hk : ∀ i ∈ I, t < k i ∧ k i < p)
    (serve : ∀ Y ⊆ U, Y.card = p+t → ∃ i ∈ I, Y ∈ R i ∧ (Y ∩ A i).card = k i) :
    let T := U.powersetCard t
    ∃ G ⊆ I, p ≤ 2 * G.card ∧
      ∀ i ∈ G, p * T.card ≤ 2 * I.card * (T.filter fun B => ∃ Y ∈ R i, B ⊆ Y).card := by
  intro T
  have hpos : 0 < T.card := by
    obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show t ≤ U.card by omega)
    exact card_pos.mpr ⟨B, mem_powersetCard.mpr ⟨hB,hb⟩⟩
  let cnt (i : ι) := (T.filter fun B => ∃ Y ∈ R i, B ⊆ Y).card
  have total : p * T.card ≤ ∑ i ∈ I, cnt i := by
    calc
      _ = ∑ _B ∈ T, p := by simp [mul_comm]
      _ ≤ ∑ B ∈ T, (I.filter fun i => ∃ Y ∈ R i, B ⊆ Y).card := by
        refine sum_le_sum fun B hb => ?_
        obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hb
        exact balanced_chain_robust_cut U hU I A k R hk serve B h₁ h₂
      _ = _ := by simp only [cnt, card_filter]; rw [sum_comm]
  have hi : 0 < I.card := by
    by_contra! h
    rw [card_eq_zero.mp (by omega : I.card = 0), sum_empty] at total
    exact (Nat.mul_pos (Fact.out : p.Prime).pos hpos).not_ge total
  let G := I.filter (fun i => p*T.card ≤ 2*I.card*cnt i)
  refine ⟨G, filter_subset _ _, ?_, fun i h => (mem_filter.mp h).2⟩
  have each (i : ι) (h : i ∈ I) :
      2*I.card * cnt i ≤ p*T.card + if i ∈ G then 2*I.card*T.card else 0 := by
    split
    · have hle : cnt i ≤ T.card := card_filter_le _ _
      exact le_add_left (Nat.mul_le_mul_left _ hle)
    · next he =>
      exact Nat.le_of_lt (lt_of_not_ge (fun hn => he (mem_filter.mpr ⟨h,hn⟩)))
  have tot := Nat.mul_le_mul_left (2*I.card) total
  rw [mul_sum] at tot
  have cap := tot.trans (sum_le_sum each)
  have eq : I.filter (· ∈ G) = G := by
    ext i
    simp [G]
  rw [sum_add_distrib, ← sum_filter, eq, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at cap
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hi hpos)
  nlinarith only [cap]

end BalancedChainDensity

open Finset in

theorem balanced_chain_matching_rich_cut {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {p t : ℕ} [Fact p.Prime] (U : Finset α) (hU : U.card = 2*(p+t))
    (ht : 2 ≤ t) (hsize : U.card ≤ 8*t)
    (I : Finset ι) (A : ι → Finset α) (k : ι → ℕ) (R : ι → Finset (Finset α))
    (hk : ∀ i ∈ I, t < k i ∧ k i < p)
    (serve : ∀ Y ⊆ U, Y.card = p+t → ∃ i ∈ I, Y ∈ R i ∧ (Y ∩ A i).card = k i) :
    ∃ G ⊆ I, p ≤ 2 * G.card ∧
      ∀ i ∈ G, ∀ m : ℕ, ∀ M : Finset (Finset (Finset α)),
        (∀ P ∈ M, P.card = m ∧ (∀ e ∈ P, e ⊆ U ∧ e.card = 2) ∧
          ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f) →
        (∀ Y ∈ R i, ∃ P ∈ M, ∀ e ∈ P, ¬ e ⊆ Y) →
        p * 128^m ≤ 2 * I.card * (M.card * 127^m) := by
  obtain ⟨G,hG,hp,hcnt⟩ := BalancedChainDensity.many U hU I A k R hk serve
  refine ⟨G, hG, hp, ?_⟩
  intro i hi m M hM cover
  let T := U.powersetCard t
  let C := T.filter fun B => ∃ Y ∈ R i, B ⊆ Y
  let K (P : Finset (Finset α)) := T.filter fun B => ∀ e ∈ P, ¬e ⊆ B
  have hsub : C ⊆ M.biUnion K := by
    intro B hB
    obtain ⟨hT,Y,hY,hBY⟩ := mem_filter.mp hB
    obtain ⟨P,hP,h⟩ := cover Y hY
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨hT, fun e he hle => h e he (hle.trans hBY)⟩⟩
  have key : 128^m * C.card ≤ M.card * 127^m * T.card := by
    calc
      _ ≤ 128^m * ∑ P ∈ M, (K P).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
      _ = ∑ P ∈ M, 128^m * (K P).card := mul_sum _ _ _
      _ ≤ ∑ _P ∈ M, 127^m * T.card := by
        refine sum_le_sum fun P hP => ?_
        obtain ⟨hm,hpair,hdis⟩ := hM P hP
        rw [← hm]
        exact balanced_chain_matching_avoid U P t ht hsize hpair hdis
      _ = _ := by simp [mul_assoc]
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show t ≤ U.card by omega)
  have hpos : 0 < T.card := card_pos.mpr ⟨B, mem_powersetCard.mpr ⟨hB,hb⟩⟩
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = 128^m * (p * T.card) := by ring
    _ ≤ 128^m * (2 * I.card * C.card) := Nat.mul_le_mul_left _ (hcnt i hi)
    _ = 2 * I.card * (128^m * C.card) := by ring
    _ ≤ 2 * I.card * (M.card * 127^m * T.card) := Nat.mul_le_mul_left _ key
    _ = _ := by ring
