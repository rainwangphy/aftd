import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainGhostRare
import AFTD.Kb.Tcs.BalancedChainGhostEquiv

/-!
# balanced_chain_sparse_sample

Topic: combinatorics   Node: 1514ad6925bd

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, from the gap in size in §7 of arXiv:2612.39219.

Let G be a family of subsets of a finite nonempty alphabet, each of size at most the alphabet size divided by 2l (with no restriction if l is zero). Suppose on every word of length k+l, at most M distinct sets of positions are selected by membership in members of G. Then the fraction of length-k words contained entirely in a member of G is at most 2M divided by the binomial coefficient k+l choose k.
-/

open Finset
set_option maxHeartbeats 1000000 in

theorem balanced_chain_sparse_sample {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    (G : Finset (Finset β)) (k l M : ℕ)
    (small : ∀ S ∈ G, 2*l*S.card ≤ Fintype.card β)
    (growth : ∀ x : Fin (k+l) → β,
      (G.image (fun S => univ.filter (fun i => x i ∈ S))).card ≤ M) :
    (k+l).choose k * (univ.filter (fun x : Fin k → β => ∃ S ∈ G, ∀ i, x i ∈ S)).card ≤
      2*M*(Fintype.card β)^k := by
  classical
  let n := Fintype.card β
  let B := univ.filter (fun x : Fin k → β => ∃ S ∈ G, ∀ i, x i ∈ S)
  let good := fun (x : Fin k → β) (y : Fin l → β) =>
    ∃ S ∈ G, (∀ i, x i ∈ S) ∧ ∀ j, y j ∉ S
  let T := univ.filter (fun p : (Fin k → β) × (Fin l → β) => good p.1 p.2)
  have lower : B.card * n^l ≤ 2 * T.card := by
    have fibers : ∀ x ∈ B, n^l ≤ 2*(T.filter (fun p => p.1 = x)).card := by
      intro x hx
      obtain ⟨S,hs,hx⟩ := (mem_filter.mp hx).2
      let V := univ.filter (fun y : Fin l → β => ∀ i, y i ∉ S)
      have le : V.card ≤ (T.filter (fun p => p.1 = x)).card := by
        apply card_le_card_of_injOn (Prod.mk x)
        · intro y hy
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,S,hs,hx,(mem_filter.mp hy).2⟩,rfl⟩
        · intro y _ z _ eq
          exact congrArg Prod.snd eq
      exact (balanced_chain_ghost_rare l S (small S hs)).trans (Nat.mul_le_mul_left 2 le)
    have val := sum_le_sum fibers
    rw [← mul_sum,sum_card_fiberwise_eq_card_filter T B Prod.fst] at val
    have eq : T.filter (fun p => p.1 ∈ B) = T := filter_true_of_mem (by
      intro p hp
      obtain ⟨S,hs,hx,_⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _,S,hs,hx⟩)
    simp only [sum_const,nsmul_eq_mul,eq] at val
    exact val
  let H := powersetCard k (univ : Finset (Fin (k+l)))
  let seen := fun (I : Finset (Fin (k+l))) (x : Fin (k+l) → β) =>
    ∃ S ∈ G, univ.filter (fun i => x i ∈ S) = I
  have upper : (k+l).choose k * T.card ≤ n^(k+l)*M := by
    have left : ∀ I ∈ H, T.card ≤ ((univ : Finset (Fin (k+l) → β)).bipartiteAbove seen I).card := by
      intro I hi
      have := balanced_chain_ghost_equiv k l I (mem_powersetCard.mp hi).2 G
      exact this.ge
    have right : ∀ x ∈ (univ : Finset (Fin (k+l) → β)), (H.bipartiteBelow seen x).card ≤ M := by
      intro x _
      refine le_trans (card_le_card ?_) (growth x)
      intro I hi
      obtain ⟨S,hs,he⟩ := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨S,hs,he⟩
    have val := card_nsmul_le_card_nsmul seen left right
    simpa [H,n,card_powersetCard,Fintype.card_fun] using val
  have hn : 0 < n := Fintype.card_pos
  change (k+l).choose k * B.card ≤ 2*M*n^k
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn l)
  calc
    _ = (k+l).choose k * (B.card * n^l) := by ring
    _ ≤ (k+l).choose k * (2*T.card) := Nat.mul_le_mul_left _ lower
    _ = 2*((k+l).choose k*T.card) := by ring
    _ ≤ 2*(n^(k+l)*M) := Nat.mul_le_mul_left _ upper
    _ = _ := by rw [pow_add]; ring
