import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainTripleZeros

/-!
# balanced_chain_profile_average

Topic: combinatorics   Node: 145a9ac62a6e

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

On at most 8t labels consider trials with designated blocks J and sets S of surviving eight-colorings on triples of label copies. Suppose each trial designating at least 2N blocks survives in at most a fraction 1/H of colorings. Among any HN or more eligible blocks out of 2HN there is a block and coloring with at most t/8 fully zero labels and at most a fraction 8/H of trials both designating the block and surviving, for t, H and N positive.
-/

open Finset in
set_option maxHeartbeats 800000 in
theorem balanced_chain_profile_average {α ι : Type} [Fintype α] [DecidableEq α]
    {t N H : ℕ} (tp : 0 < t) (sz : Fintype.card α ≤ 8*t) (np : 0 < N) (hp : 0 < H)
    (I : Finset ι) (J : ι → Finset ℕ) (S : ι → Finset (α × Fin 3 → Fin 8))
    (rare : ∀ r ∈ I, 2*N ≤ (J r).card →
      H * (S r).card ≤ Fintype.card (α × Fin 3 → Fin 8))
    (G : Finset ℕ) (gs : G ⊆ range (2*H*N)) (many : H*N ≤ G.card) :
    ∃ f : α × Fin 3 → Fin 8, ∃ j ∈ G,
      8 * (univ.filter (fun x : α => ∀ i, f (x,i) = 0)).card ≤ t ∧
      H * (I.filter (fun r => j ∈ J r ∧ f ∈ S r)).card ≤ 8*I.card := by
  classical
  let m := Fintype.card (α × Fin 3 → Fin 8)
  let c (f : α × Fin 3 → Fin 8) := (univ.filter (fun x : α => ∀ i, f (x,i) = 0)).card
  let D := univ.filter (fun f => 8 * c f ≤ t)
  let W := univ.filter (fun f => ¬ 8 * c f ≤ t)
  have parts : D.card + W.card = m :=
    (card_filter_add_card_filter_not (s := univ) (fun f => 8 * c f ≤ t)).trans card_univ
  have light : m ≤ 4*D.card := by
    have bad : W.card * t ≤ 8 * ∑ f, c f := by
      calc
        _ = ∑ _f ∈ W, t := by rw [sum_const,smul_eq_mul]
        _ ≤ ∑ f ∈ W, 8*c f := by
          apply sum_le_sum
          intro f hf
          exact (Nat.lt_of_not_ge (mem_filter.mp hf).2).le
        _ = 8 * ∑ f ∈ W, c f := by rw [mul_sum]
        _ ≤ _ := Nat.mul_le_mul_left 8
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
    have b : 8*W.card ≤ m := by
      apply Nat.le_of_mul_le_mul_right _ tp
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 by decide)
      calc
        8*(8*W.card*t) = 64*(W.card*t) := by ring
        _ ≤ 64*(8 * ∑ f, c f) := Nat.mul_le_mul_left _ bad
        _ = 512 * ∑ f, c f := by ring
        _ = Fintype.card α * m := balanced_chain_triple_zeros (α := α)
        _ ≤ 8*t*m := Nat.mul_le_mul_right m sz
        _ = 8*(m*t) := by ring
    omega
  let Z := D ×ˢ G
  have zn : Z.Nonempty := by
    have mp : 0 < m := Fintype.card_pos
    exact (card_pos.mp (show 0 < D.card by omega)).product
      (card_pos.mp ((Nat.mul_pos hp np).trans_le many))
  let hit (z : (α × Fin 3 → Fin 8) × ℕ) (r : ι) := z.2 ∈ J r ∧ z.1 ∈ S r
  have bound (r : ι) (hr : r ∈ I) :
      H * (Z.filter (fun z => hit z r)).card ≤ 8*Z.card := by
    by_cases e : 2*N ≤ (J r).card
    · have sub : Z.filter (fun z => hit z r) ⊆ (S r) ×ˢ range (2*H*N) := by
        intro z hz
        obtain ⟨mem,_,hs⟩ := mem_filter.mp hz
        exact mem_product.mpr ⟨hs,gs (mem_product.mp mem).2⟩
      calc
        _ ≤ H * ((S r) ×ˢ range (2*H*N)).card := Nat.mul_le_mul_left H (card_le_card sub)
        _ = H * (S r).card * (2*H*N) := by rw [card_product,card_range,Nat.mul_assoc H (S r).card]
        _ ≤ (4*D.card) * (2*H*N) := Nat.mul_le_mul_right _ ((rare r hr e).trans light)
        _ = 8*(D.card*(H*N)) := by ring
        _ ≤ 8*(D.card*G.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ many)
        _ = _ := by rw [show Z.card = D.card*G.card from card_product D G]
    · have sub : Z.filter (fun z => hit z r) ⊆ D ×ˢ (J r) := by
        intro z hz
        obtain ⟨mem,hj,_⟩ := mem_filter.mp hz
        exact mem_product.mpr ⟨(mem_product.mp mem).1,hj⟩
      calc
        _ ≤ H * (D ×ˢ (J r)).card := Nat.mul_le_mul_left H (card_le_card sub)
        _ = H * (D.card * (J r).card) := by rw [card_product]
        _ ≤ H * (D.card * (2*N)) := Nat.mul_le_mul_left H
          (Nat.mul_le_mul_left _ (Nat.lt_of_not_ge e).le)
        _ = 2*(D.card*(H*N)) := by ring
        _ ≤ 8*(D.card*G.card) :=
          Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _ many)
        _ = _ := by rw [show Z.card = D.card*G.card from card_product D G]
  have budget : (∑ z ∈ Z, H * (I.filter (fun r => hit z r)).card) ≤
      ∑ _z ∈ Z, 8*I.card := by
    have swap : (∑ z ∈ Z, (I.filter (fun r => hit z r)).card) =
        ∑ r ∈ I, (Z.filter (fun z => hit z r)).card := by
      simp only [card_filter]
      rw [sum_comm]
    rw [← mul_sum,swap,mul_sum]
    calc
      _ ≤ ∑ _r ∈ I, 8*Z.card := sum_le_sum bound
      _ = _ := by rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]; ring
  obtain ⟨z,hz,hsmall⟩ := exists_le_of_sum_le zn budget
  obtain ⟨hd,hg⟩ := mem_product.mp hz
  exact ⟨z.1,z.2,hg,(mem_filter.mp hd).2,hsmall⟩
