import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxSuperadditive
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono

/-!
# slow_color_repeated_roots

Topic: combinatorial_games   Node: 6471e54df27d

Provenance: helper lemma. Helper for slow_color_degenerate_ratio_every_k, OP-4562, Hexagon 2612.07336v1, Question 7.1 (degeneracy). Extends the construction of sum_color_cost_degenerate_three_block_counterexample.

Let a finite simple graph contain q ≥ 2 pairwise disjoint vertex sets, each with a distinguished root, all the roots pairwise adjacent. Suppose each set has slow-color cost at least a+2 when only its vertices remain, and cost at least a upon deletion of its root. Then the whole graph has cost at least qa+q(q+1)/2+1.
-/

open Finset

theorem slow_color_repeated_roots {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (G : SimpleGraph V) (B : ι → Finset V) (r : ι → V)
    (a : ℕ) (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (root : ∀ i, r i ∈ B i) (adj : ∀ i j, i ≠ j → G.Adj (r i) (r j))
    (del : ∀ i, a ≤ sumColorCost.aux G ((B i).erase (r i)).card ((B i).erase (r i)) le_rfl)
    (full : ∀ i, a + 2 ≤ sumColorCost.aux G (B i).card (B i) le_rfl)
    (many : 2 ≤ Fintype.card ι) :
    Fintype.card ι * a + (Fintype.card ι * (Fintype.card ι + 1) / 2 + 1) ≤ sumColorCost G := by
  classical
  have inj : Function.Injective r := by
    intro i j e
    by_contra ne
    exact (adj i j ne).ne e
  have go (n : ℕ) : 2 ≤ n → ∀ (F : Finset ι), F.card = n →
      ∀ S : Finset V, (∀ i ∈ F, B i ⊆ S) →
      n * a + (n * (n + 1) / 2 + 1) ≤ sumColorCost.aux G S.card S le_rfl := by
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn F hF S hs
      -- With two untouched blocks, take the two full scores.
      by_cases h : n = 1
      · subst n
        obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp hF
        have z := slow_color_aux_superadditive G (B i) (B j) S
          (hs i (by simp)) (hs j (by simp)) (dis i j ne) _ _ _ le_rfl le_rfl le_rfl
        exact le_trans (by omega : 2 * a + (2 * (2 + 1) / 2 + 1) ≤ a + 2 + (a + 2))
          ((Nat.add_le_add (full i) (full j)).trans z)
      have hn' : 2 ≤ n := by omega
      -- Mark all the surviving roots. A nonempty independent reply is a singleton.
      have sub : F.image r ⊆ S := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact hs i hi (root i)
      obtain ⟨I,u,hu,im,ine,ind,b⟩ :=
        slow_color_aux_reply G S (F.image r) sub _ le_rfl
      have size : (F.image r).card = n + 1 := (card_image_of_injective F inj).trans hF
      obtain ⟨x,hx⟩ := ine (card_pos.mp (by omega))
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (im hx)
      have one : I = {r i} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
        intro y hy
        obtain ⟨j,_,rfl⟩ := mem_image.mp (im hy)
        apply mem_singleton.mpr
        by_contra ne
        exact ind hy hx ne (adj j i (fun e => ne (congrArg r e)))
      -- Split off the deleted block and recur on the other whole blocks.
      let U := (F.erase i).biUnion B
      have rest : ∀ j ∈ F.erase i, B j ⊆ U := by
        intro j hj y hy
        exact mem_biUnion.mpr ⟨j,hj,hy⟩
      have apart : Disjoint (B i) U := by
        apply disjoint_left.mpr
        intro y hy hy'
        obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hy'
        exact disjoint_left.mp (dis j i (mem_erase.mp hj).1) hj' hy
      have subD : (B i).erase (r i) ⊆ S \ I := by
        rw [one]
        intro y hy
        obtain ⟨ne,hy'⟩ := mem_erase.mp hy
        exact mem_sdiff.mpr ⟨hs i hi hy',fun e => ne (mem_singleton.mp e)⟩
      have subU : U ⊆ S \ I := by
        rw [one]
        intro y hy
        obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hy
        refine mem_sdiff.mpr ⟨hs j (mem_erase.mp hj).2 hj',?_⟩
        intro e
        exact disjoint_left.mp apart (root i) ((mem_singleton.mp e) ▸ hy)
      have lower := ih hn' (F.erase i) (by rw [card_erase_of_mem hi,hF]; omega) U rest
      have z := slow_color_aux_superadditive G ((B i).erase (r i)) U (S \ I) subD subU
        (disjoint_left.mpr fun _ hy => disjoint_left.mp apart (mem_erase.mp hy).2)
        _ _ _ le_rfl le_rfl hu
      have zz := (Nat.add_le_add (del i) lower).trans z
      rw [size] at b
      have tri : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      change (n + 1) * a + ((n + 1) * (n + 1 + 1) / 2 + 1) ≤ _
      rw [tri, Nat.add_mul n 1 a, one_mul]
      omega
  exact go (Fintype.card ι) many univ card_univ univ (fun _ _ => subset_univ _)
