import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFreeBlockOrder
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_avoid_blocks

Topic: combinatorics   Node: a13c9ac5d457

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

Suppose there are m disjoint b-label blocks with m≥b!·b. Give each block an anchor outside all blocks. If for each block one can prescribe an order on it such that the words of F with that order have at most two orders on the block plus its anchor, then (b+1)|F|≤3n!.
-/

set_option maxHeartbeats 1300000
open UBound Finset UBloom
open scoped Classical
namespace UBloom

lemma First {n b : ℕ} (S : Pool n) (r : Fin n) (sc : S.card = b) (rn : r ∉ S)
    (F G : Fam n) (p q d : Word n)
    (free : ∀ a ∈ G, ∀ c : Word n, Same c a (univ \ insert r S) → c ∈ G)
    (lose : ∀ a ∈ F, Same a p S → Same a q (insert r S) ∨ Same a d (insert r S)) :
    let H := G.filter (fun a => Same a p S)
    b.factorial * H.card = G.card ∧ (b+1) * (F ∩ H).card ≤ 2 * H.card := by
  intro H
  have e : b.factorial * H.card = G.card := by
    rw [← sc]
    apply ulam_free_block_order
    exact fun a ha c h => free a ha c (h.mono (sdiff_subset_sdiff (Subset.refl _)
      (subset_insert _ _)))
  refine ⟨e,?_⟩
  let K := insert r S
  let T (v : Word n) := G.filter fun c => Same c v K
  have eq (v : Word n) : b.factorial * ((b+1)*(T v).card) = G.card := by
    have h := ulam_free_block_order G K v free
    rw [show K.card = b+1 by simp [K,rn,sc],Nat.factorial_succ,mul_comm (b+1),mul_assoc] at h
    exact h
  have sub : F ∩ H ⊆ T q ∪ T d := by
    intro a ha
    obtain ⟨af,ah⟩ := mem_inter.mp ha
    obtain ⟨ag,ap⟩ := mem_filter.mp ah
    exact mem_union.mpr ((lose a af ap).imp (fun h => mem_filter.mpr ⟨ag,h⟩)
      (fun h => mem_filter.mpr ⟨ag,h⟩))
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le _ _))).trans
  have same (v) : (b+1)*(T v).card = H.card :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) ((eq v).trans e.symm)
  rw [mul_add,same,same,two_mul]

end UBloom

theorem ulam_avoid_blocks {n m b : ℕ} (S : Fin m → Pool n) (r : Fin m → Fin n)
    (sc : ∀ i, (S i).card = b) (many : b.factorial * b ≤ m)
    (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (out : ∀ i j, r i ∉ S j)
    (F : Fam n)
    (lose : ∀ i, ∃ p q d : Word n, ∀ a ∈ F, Same a p (S i) →
      Same a q (insert (r i) (S i)) ∨ Same a d (insert (r i) (S i))) :
    (b+1) * F.card ≤ 3 * n.factorial := by
  choose p q d h using lose
  let G (I : Finset (Fin m)) := (univ : Fam n).filter fun a => ∀ i ∈ I, ¬ Same a (p i) (S i)
  let N := n.factorial
  let L := b.factorial
  have bound (I : Finset (Fin m)) :
      (L+I.card) * (G I).card ≤ L * N ∧
      (b+1)*F.card + 2*(G I).card ≤ 2*N + (b+1)*(F ∩ G I).card := by
    induction I using Finset.induction_on with
    | empty =>
      have eq : G ∅ = univ := by simp [G]
      simp [eq,N,Fintype.card_perm,add_comm]
    | @insert i I ni ih =>
      have free : ∀ a ∈ G I, ∀ c : Word n, Same c a (univ \ insert (r i) (S i)) → c ∈ G I := by
        intro a ha c co
        refine mem_filter.mpr ⟨mem_univ _,fun j hj sj => ?_⟩
        apply (mem_filter.mp ha).2 j hj
        apply Same.trans _ sj
        apply co.symm.mono
        intro x hx
        refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
        intro u
        rcases mem_insert.mp u with e|e
        · exact out i j (e ▸ hx)
        · exact disjoint_left.mp (dis i j (fun ij => ni (ij.symm ▸ hj))) e hx
      let H := (G I).filter fun a => Same a (p i) (S i)
      have sub : H ⊆ G I := filter_subset _ _
      obtain ⟨freq,price⟩ := First _ _ (sc i) (out i i) F (G I) (p i) (q i) (d i) free (h i)
      change L * H.card = (G I).card at freq
      change (b+1)*(F ∩ H).card ≤ 2*H.card at price
      have eq : G (insert i I) = G I \ H := by
        ext a
        simp only [G,H,mem_sdiff,mem_filter,mem_univ,true_and,forall_mem_insert]
        tauto
      have split : (G (insert i I)).card + H.card = (G I).card := by
        rw [eq,card_sdiff_add_card_eq_card sub]
      have split' : (F ∩ G (insert i I)).card + (F ∩ H).card = (F ∩ G I).card := by
        have r : F ∩ G (insert i I) = (F ∩ G I) \ (F ∩ H) := by
          rw [eq]
          ext a
          simp only [mem_sdiff,mem_inter]
          tauto
        rw [r,card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl _) sub)]
      constructor
      · rw [card_insert_of_notMem ni]
        have h0 := Nat.mul_le_mul_left I.card (show (G (insert i I)).card ≤ (G I).card by omega)
        have h1 := congrArg (L * ·) split
        rw [mul_add] at h1
        simp only [add_mul,one_mul] at *
        omega
      · have h1 := congrArg ((b+1) * ·) split'
        rw [mul_add] at h1
        omega
  obtain ⟨e,g⟩ := bound univ
  rw [card_univ,Fintype.card_fin] at e
  have sm : (b+1)*(G univ).card ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos b)
    rw [← mul_assoc,mul_add,mul_one,add_comm (b.factorial*b)]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left many _)).trans e
  have sub := Nat.mul_le_mul_left (b+1) (card_le_card (show F ∩ G univ ⊆ G univ from inter_subset_right))
  unfold N at *
  omega
