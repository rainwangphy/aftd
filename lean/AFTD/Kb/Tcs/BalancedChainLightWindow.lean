import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainLightScale
import AFTD.Kb.Tcs.BalancedChainLocalPins
import AFTD.Kb.Tcs.BalancedChainMetricCut

/-!
# balanced_chain_light_window

Topic: combinatorics   Node: 06f86554213d

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For each C there is a positive scale L with the following property. On 2(p+t) sites with p prime, p ≤ 3t, h ≤ t, 6h ≤ p and t+3h ≤ k ≤ p−3h, let |F| ≤ Ch. Prescribe W of size at most t/4. If every half-set Y containing W has a related X in F meeting Y in k sites, there are at least h/2 such starts, at most r+1 in any ball of radius r, each witnessed by some Y containing W, for which every balanced increment between nested members of F above X of length at least 2L and finishing within 4L of X has strictly fewer than half its sites in W.
-/

open Finset in
set_option maxHeartbeats 2200000 in
theorem balanced_chain_light_window (C : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ {p t h k : ℕ} [Fact p.Prime],
      p ≤ 3*t → h ≤ t → 6*h ≤ p → t + 3*h ≤ k → k + 3*h ≤ p →
      ∀ (F : Finset (Finset (Fin (2*(p+t))))) (W : Finset (Fin (2*(p+t)))),
      F.card ≤ C*h → 4*W.card ≤ t →
      ∀ (R : Finset (Fin (2*(p+t))) → Finset (Fin (2*(p+t))) → Prop),
      (∀ Y : Finset (Fin (2*(p+t))), Y.card = p+t → W ⊆ Y →
        ∃ X ∈ F, R Y X ∧ (Y ∩ X).card = k) →
      ∃ G ⊆ F, h ≤ 2*G.card ∧ (∀ B : Finset (Fin (2*(p+t))), ∀ r : ℕ,
        (G.filter (fun X => (X \ B).card ≤ r ∧ (B \ X).card ≤ r)).card ≤ r+1) ∧
      ∀ X ∈ G, ∃ Y : Finset (Fin (2*(p+t))), Y.card = p+t ∧ W ⊆ Y ∧
        R Y X ∧ (Y ∩ X).card = k ∧
        ∀ S ∈ F, ∀ T ∈ F, X ⊆ S → S ⊆ T → (T \ X).card ≤ 4*L →
          2*L ≤ (T \ S).card → 2*((T \ S) ∩ Y).card = (T \ S).card →
          2*((T \ S) ∩ W).card < (T \ S).card := by
  classical
  obtain ⟨L,lp,ex⟩ := balanced_chain_light_scale C
  refine ⟨L,lp,?_⟩
  intro p t h k _ tp ht six lo hi F W size w R cover
  obtain ⟨P,wp,cp,restrict⟩ := balanced_chain_local_pins lp tp ht ex F size W w
  let A := F.filter fun X => ∃ Y : Finset (Fin (2*(p+t))),
    Y.card = p+t ∧ P ⊆ Y ∧ R Y X ∧ (Y ∩ X).card = k
  have serve : ∀ Y ⊆ (univ : Finset (Fin (2*(p+t)))), P ⊆ Y → Y.card = p+t →
      ∃ X ∈ A, (Y ∩ X).card = k := by
    intro Y _ py cy
    obtain ⟨X,hx,r,eq⟩ := cover Y cy (wp.trans py)
    exact ⟨X,mem_filter.mpr ⟨hx,Y,cy,py,r,eq⟩,eq⟩
  obtain ⟨B,bs,nb,spread⟩ := balanced_chain_metric_cut univ P
    (by rw [card_univ,Fintype.card_fin]) (subset_univ _) cp lo hi six A serve
  have bf := bs.trans (show A ⊆ F from filter_subset _ _)
  obtain ⟨G,gs,num,hit⟩ := restrict B bf nb (fun Z => spread Z _)
  refine ⟨G,gs.trans bf,by omega,?_,?_⟩
  · intro Z r
    exact (card_le_card (filter_subset_filter _ gs)).trans (spread Z r)
  intro X hx
  obtain ⟨Y,cy,py,ry,ky⟩ := (mem_filter.mp (bs (gs hx))).2
  have wy := wp.trans py
  refine ⟨Y,cy,wy,ry,ky,?_⟩
  intro S hs T ht xs st xt lo eq
  have low : L ≤ ((T \ S) \ W).card := by
    have split := card_inter_add_card_sdiff (T \ S) W
    have cmp : ((T \ S) ∩ W).card ≤ ((T \ S) ∩ Y).card :=
      card_le_card (inter_subset_inter (Subset.refl _) wy)
    omega
  have small : (S \ X).card ≤ 4*L :=
    (card_le_card (sdiff_subset_sdiff st (Subset.refl _))).trans xt
  obtain ⟨x,hx',xp⟩ := hit X hx S hs T ht
    (by rw [sdiff_eq_empty_iff_subset.mpr xs]; simp) small
    (by rw [sdiff_eq_empty_iff_subset.mpr (xs.trans st)]; simp) xt low
  have lt : ((T \ S) ∩ W).card < ((T \ S) ∩ Y).card := by
    apply card_lt_card
    refine ⟨inter_subset_inter (Subset.refl _) wy,?_⟩
    intro h
    obtain ⟨inD,nw⟩ := mem_sdiff.mp hx'
    exact nw (mem_inter.mp (h (mem_inter.mpr ⟨inD,py xp⟩))).2
  omega
