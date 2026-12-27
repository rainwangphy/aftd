import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorTwelveStrategy
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxSuperadditive
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxMono
import AFTD.Kb.GameTheoryEconomics.SlowColorAuxReply

/-!
# slow_color_twelve_scores

Topic: combinatorial_games   Node: 12ce2d35d6de

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

A graph containing the specified twelve-vertex block has induced slow-color cost at least 24 on the block, and at least 22 on the first eleven vertices. Additional edges are allowed.
-/

open Finset in
theorem slow_color_twelve_scores {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Fin 12 → V) (inj : Function.Injective e)
    (edges : ∀ x y : Fin 12, ((![1312,3648,1408,640,1152,257,3586,1052,1573,330,471,66] : Fin 12 → ℕ) x).testBit y.val = true → G.Adj (e x) (e y)) :
    (let T := (univ.erase (11 : Fin 12)).image e
     let S := univ.image e
     22 ≤ sumColorCost.aux G T.card T le_rfl ∧ 24 ≤ sumColorCost.aux G S.card S le_rfl) := by
  classical
  let P := fun (A : Finset (Fin 12)) (t : ℕ) =>
    t ≤ sumColorCost.aux G (A.image e).card (A.image e) le_rfl
  apply slow_color_twelve_strategy P
  · intro S t le
    obtain ⟨I,n,hn,_,_,_,b⟩ :=
      slow_color_aux_reply G (S.image e) (S.image e) Subset.rfl _ le_rfl
    have sub := le.trans (le_of_eq (card_image_of_injective S inj).symm)
    exact sub.trans ((Nat.le_add_right _ _).trans b)
  · intro A B a b S t pa pb h
    obtain ⟨dj,ha,hb,le⟩ := h
    have dis : Disjoint (A.image e) (B.image e) := by
      apply disjoint_left.mpr
      intro v h1 h2
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h1
      obtain ⟨y,hy,eq⟩ := mem_image.mp h2
      exact disjoint_left.mp dj hx (inj eq ▸ hy)
    exact le.trans ((Nat.add_le_add pa pb).trans (slow_color_aux_superadditive G
      (A.image e) (B.image e) (S.image e) (image_subset_image ha) (image_subset_image hb) dis
      _ _ _ le_rfl le_rfl le_rfl))
  · intro L S M t marked h
    obtain ⟨ms,price,cover⟩ := h
    obtain ⟨J,n,hn,jm,_,jj,b⟩ :=
      slow_color_aux_reply G (S.image e) (M.toFinset.image e) (image_subset_image ms) _ le_rfl
    let I := M.filter fun x => e x ∈ J
    have ind : ∀ x ∈ I, ∀ y ∈ I, ((![1312,3648,1408,640,1152,257,3586,1052,1573,330,471,66] : Fin 12 → ℕ) x).testBit y.val = false := by
      intro x hx y hy
      by_contra! bad
      have g := edges x y (by simpa using bad)
      exact jj (of_decide_eq_true (List.mem_filter.mp hx).2) (of_decide_eq_true (List.mem_filter.mp hy).2) g.ne g
    obtain ⟨c,cl,remain⟩ := cover I (List.mem_sublists.mpr (List.filter_sublist)) ind
    obtain ⟨csub,bound⟩ := price c cl
    have sub : c.1.image e ⊆ S.image e \ J := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have xs := csub hx
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ xs,?_⟩
      intro ex
      obtain ⟨z,zm,eq⟩ := mem_image.mp (jm ex)
      exact remain x (List.mem_filter.mpr ⟨List.mem_toFinset.mp (inj eq ▸ zm),decide_eq_true ex⟩) hx
    rw [card_image_of_injective _ inj] at b
    exact bound.trans ((Nat.add_le_add_left ((marked c cl).trans
      (slow_color_aux_mono G _ _ _ _ sub le_rfl hn)) _).trans b)
