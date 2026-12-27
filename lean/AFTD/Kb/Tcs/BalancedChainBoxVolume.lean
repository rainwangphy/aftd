import AFTD.Prelude

/-!
# balanced_chain_box_volume

Topic: combinatorics   Node: 26027362f20e

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. For simultaneous tests of several nested even ranks, use their disjoint differences. See experiment 84115.

For a finite collection of axis-parallel boxes in a unit cube, suppose each pair is separated along some axis with touching allowed. The sum of their volumes is at most one.
-/

open Finset in
set_option maxHeartbeats 1800000 in
theorem balanced_chain_box_volume {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (E : Finset α) (lo hi : α → ι → ℝ)
    (bounds : ∀ x ∈ E, ∀ i, 0 ≤ lo x i ∧ lo x i ≤ hi x i ∧ hi x i ≤ 1)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ i, hi x i ≤ lo y i ∨ hi y i ≤ lo x i) :
    (∑ x ∈ E, ∏ i, (hi x i - lo x i)) ≤ 1 := by
  -- Clip every box at a separating hyperplane. On each side at least one
  -- box has zero volume, so induction works even for degenerate boxes.
  let vol (l h : ι → ℝ) := ∏ i, (h i - l i)
  let clip (i : ι) (g : ℝ → ℝ) (l : ι → ℝ) (j : ι) :=
    if j = i then g (l j) else l j
  have factor (i : ι) (g : ℝ → ℝ) (l h : ι → ℝ) :
      vol (clip i g l) (clip i g h) =
        (g (h i) - g (l i)) * ∏ j ∈ univ.erase i, (h j - l j) := by
    unfold vol
    rw [← mul_prod_erase univ (fun j => clip i g h j - clip i g l j) (mem_univ i)]
    have rest : (∏ j ∈ univ.erase i, (clip i g h j - clip i g l j)) =
        ∏ j ∈ univ.erase i, (h j - l j) := by
      refine prod_congr rfl ?_
      intro j hj
      simp only [clip, if_neg (mem_erase.mp hj).1]
    rw [rest]
    simp only [clip, if_pos rfl]
  have cut (i : ι) (t : ℝ) (l h : ι → ℝ) :
      vol l h =
        vol (clip i (fun z => min z t) l) (clip i (fun z => min z t) h) +
        vol (clip i (fun z => max z t) l) (clip i (fun z => max z t) h) := by
    have mm (x : ℝ) : min x t + max x t = x + t := by
      rcases le_total x t with hx|hx
      · rw [min_eq_left hx, max_eq_right hx]
      · rw [min_eq_right hx, max_eq_left hx, add_comm]
    have width : min (h i) t - min (l i) t + (max (h i) t - max (l i) t) =
        h i - l i := by linarith only [mm (h i), mm (l i)]
    rw [factor i (fun z => min z t) l h, factor i (fun z => max z t) l h, ← add_mul, width]
    exact (mul_prod_erase univ (fun j => h j - l j) (mem_univ i)).symm
  have pack : ∀ k : ℕ, ∀ (D : Finset α) (a b : α → ι → ℝ) (l h : ι → ℝ),
      D.card ≤ k → (∀ i, l i ≤ h i) →
      (∀ x ∈ D, ∀ i, l i ≤ a x i ∧ a x i ≤ b x i ∧ b x i ≤ h i) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ i, b x i ≤ a y i ∨ b y i ≤ a x i) →
      (∑ x ∈ D, vol (a x) (b x)) ≤ vol l h := by
    intro k
    induction k with
    | zero =>
      intro D a b l h size ok _ _
      rw [card_eq_zero.mp (show D.card = 0 by omega), sum_empty]
      exact prod_nonneg fun i _ => sub_nonneg.mpr (ok i)
    | succ k ih =>
      intro D a b l h size ok box dis
      by_cases many : 1 < D.card
      case neg =>
        by_cases empty : D.card = 0
        · rw [card_eq_zero.mp empty, sum_empty]
          exact prod_nonneg fun i _ => sub_nonneg.mpr (ok i)
        obtain ⟨x,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
        rw [sum_singleton]
        unfold vol
        refine prod_le_prod ?_ ?_
        · exact fun i _ => sub_nonneg.mpr (box x (mem_singleton_self _) i).2.1
        · intro i _
          obtain ⟨hl,_,hh⟩ := box x (mem_singleton_self _) i
          exact sub_le_sub hh hl
      obtain ⟨u,hu,v,hv,i,gap⟩ :
          ∃ u ∈ D, ∃ v ∈ D, ∃ i, b u i ≤ a v i := by
        obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
        obtain ⟨i,hxy|hyx⟩ := dis x hx y hy ne
        · exact ⟨x,hx,y,hy,i,hxy⟩
        · exact ⟨y,hy,x,hx,i,hyx⟩
      have side (g : ℝ → ℝ) (mg : Monotone g) (z : α) (hz : z ∈ D)
          (flat : g (a z i) = g (b z i)) :
          (∑ x ∈ D, vol (clip i g (a x)) (clip i g (b x))) ≤
            vol (clip i g l) (clip i g h) := by
        have mono (x y : ι → ℝ) (j : ι) (hxy : x j ≤ y j) :
            clip i g x j ≤ clip i g y j := by
          unfold clip
          split
          · exact mg hxy
          · exact hxy
        have vanish : vol (clip i g (a z)) (clip i g (b z)) = 0 := by
          rw [factor, flat, sub_self, zero_mul]
        rw [← sum_erase_add D (fun x => vol (clip i g (a x)) (clip i g (b x))) hz,
          vanish, add_zero]
        refine ih (D.erase z) (fun x => clip i g (a x)) (fun x => clip i g (b x))
          (clip i g l) (clip i g h) ?_ (fun j => mono l h j (ok j)) ?_ ?_
        · rw [card_erase_of_mem hz]
          omega
        · intro x hx j
          obtain ⟨p,q,r⟩ := box x (mem_erase.mp hx).2 j
          exact ⟨mono l (a x) j p, mono (a x) (b x) j q, mono (b x) h j r⟩
        · intro x hx y hy ne
          obtain ⟨j,hxy|hyx⟩ := dis x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 ne
          · exact ⟨j, Or.inl (mono (b x) (a y) j hxy)⟩
          · exact ⟨j, Or.inr (mono (b y) (a x) j hyx)⟩
      let t := b u i
      have left := side (fun z => min z t) (by
          intro x y hxy
          exact min_le_min hxy le_rfl) v hv (by
            rw [min_eq_right gap, min_eq_right (gap.trans (box v hv i).2.1)])
      have right := side (fun z => max z t) (by
          intro x y hxy
          exact max_le_max hxy le_rfl) u hu (by
            rw [max_eq_right (box u hu i).2.1, max_eq_right (le_refl t)])
      have both := add_le_add left right
      rw [← sum_add_distrib] at both
      rw [cut i t l h]
      refine le_trans (le_of_eq ?_) both
      exact sum_congr rfl fun x _ => cut i t (a x) (b x)
  simpa [vol] using
    pack E.card E lo hi (fun _ => 0) (fun _ => 1) le_rfl (fun _ => zero_le_one) bounds sep
