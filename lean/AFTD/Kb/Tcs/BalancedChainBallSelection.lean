import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainDisjointBalls

/-!
# balanced_chain_ball_selection

Topic: combinatorics   Node: f2b2d5f1f31f

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For a finite family F of sets, use distance equal to the larger of the sizes of the directed differences. Some subfamily G has at most r+1 members in every ball of radius r, while F can be covered by balls of radii 3r with the sum of r+1 at most the size of G.
-/

open Finset in
set_option maxHeartbeats 1200000 in
theorem balanced_chain_ball_selection {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) :
    ∃ G ⊆ F, (∀ B : Finset α, ∀ r : ℕ,
      (G.filter (fun X => (X \ B).card ≤ r ∧ (B \ X).card ≤ r)).card ≤ r+1) ∧
    ∃ J ⊆ F, ∃ b : Finset α → Finset α, ∃ r : Finset α → ℕ,
      (∑ j ∈ J, (r j + 1)) ≤ G.card ∧
      ∀ X ∈ F, ∃ j ∈ J, (X \ b j).card ≤ 3 * r j ∧ (b j \ X).card ≤ 3 * r j := by
  classical
  let close := fun (B : Finset α) (r : ℕ) (X : Finset α) =>
    (X \ B).card ≤ r ∧ (B \ X).card ≤ r
  let ok := fun (G : Finset (Finset α)) => ∀ B r, (G.filter (close B r)).card ≤ r+1
  let A := F.powerset.filter ok
  have empty : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [ok]⟩
  obtain ⟨G,hG,top⟩ := exists_max_image A card ⟨∅,empty⟩
  obtain ⟨inc,good⟩ := mem_filter.mp hG
  have sub := mem_powerset.mp inc
  refine ⟨G,sub,good,?_⟩
  have sat : ∀ X ∈ F, ∃ B r, close B r X ∧ (G.filter (close B r)).card = r+1 := by
    intro X hx
    by_cases g : X ∈ G
    · refine ⟨X,0,by simp [close],le_antisymm (good _ _) ?_⟩
      exact card_pos.mpr ⟨X,mem_filter.mpr ⟨g,by simp [close]⟩⟩
    have bad : ¬ ok (insert X G) := by
      intro h
      have t := top _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,sub⟩),h⟩)
      rw [card_insert_of_notMem g] at t
      omega
    unfold ok at bad
    push Not at bad
    obtain ⟨B,r,lt⟩ := bad
    rw [filter_insert] at lt
    have z := good B r
    split at lt
    next h =>
      have := card_insert_le X (G.filter (close B r))
      exact ⟨B,r,h,by omega⟩
    next => omega
  choose! b r hclose hsize using sat
  let W := fun X => G.filter (close (b X) (r X))
  obtain ⟨J,js,small,near⟩ := balanced_chain_disjoint_balls F G W r
    (fun _ _ => filter_subset _ _) hsize
  refine ⟨J,js,b,r,small,?_⟩
  intro X hx
  obtain ⟨j,hj,le,Y,hxY,hjY⟩ := near X hx
  refine ⟨j,hj,?_⟩
  have step (A B C : Finset α) :
      (A \ C).card ≤ (A \ B).card + (B \ C).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x h
    obtain ⟨a,c⟩ := mem_sdiff.mp h
    by_cases e : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨e,c⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,e⟩)
  obtain ⟨a,d⟩ := hclose X hx
  obtain ⟨u,v⟩ := (mem_filter.mp hxY).2
  obtain ⟨w,z⟩ := (mem_filter.mp hjY).2
  have := step X (b X) Y
  have := step X Y (b j)
  have := step (b j) Y (b X)
  have := step (b j) (b X) X
  omega
