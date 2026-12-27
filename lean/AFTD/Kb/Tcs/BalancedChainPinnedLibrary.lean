import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainDifferenceSupport
import AFTD.Kb.Tcs.BalancedChainLightWindow

/-!
# balanced_chain_pinned_library

Topic: combinatorics   Node: 9ab59ab4e7a6

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

For each C some positive L works on 2(p+t) sites with p prime, p ≤ 3t, 0 < h ≤ t, 6h ≤ p, t+3h ≤ k ≤ p−3h and a family F of size at most Ch. Prescribe positive pins on at most t/8 sites. Suppose every half-set Y containing those pins has a start X in F meeting Y in k sites and a balanced increment between nested members of F above X of length at least 2L finishing within 4L of X. If for each Y a witness can be chosen with at least half this increment supplied by a single nested difference from a common library D, then 32L times the size of D exceeds t.
-/

open Finset in
set_option maxHeartbeats 1700000 in
theorem balanced_chain_pinned_library (C : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ {p t h k : ℕ} [Fact p.Prime],
      0 < h → p ≤ 3*t → h ≤ t → 6*h ≤ p → t + 3*h ≤ k → k + 3*h ≤ p →
      ∀ (P : Finset (Fin (2*(p+t)))), 8*P.card ≤ t → ∀ F D : Finset (Finset (Fin (2*(p+t)))), F.card ≤ C*h →
      (∀ Y : Finset (Fin (2*(p+t))), Y.card = p+t → P ⊆ Y →
        ∃ X ∈ F, (Y ∩ X).card = k ∧
          ∃ S ∈ F, ∃ T ∈ F, X ⊆ S ∧ S ⊆ T ∧ (T \ X).card ≤ 4*L ∧
            2*L ≤ (T \ S).card ∧ 2*((T \ S) ∩ Y).card = (T \ S).card ∧
            ∃ A ∈ D, ∃ B ∈ D, A ⊆ B ∧ B \ A ⊆ T \ S ∧
              (T \ S).card ≤ 2*(B \ A).card) →
      t < 32 * L * D.card := by
  classical
  obtain ⟨L,lp,win⟩ := balanced_chain_light_window C
  refine ⟨L,lp,?_⟩
  intro p t h k _ hp tp ht six lo hi P pc F D size cover
  by_contra! few
  obtain ⟨W,cw,allW⟩ := balanced_chain_difference_support D (4*L)
  have cw1 : 8*W.card ≤ t := by
    calc
      _ ≤ 8*(D.card*(4*L)) := Nat.mul_le_mul_left _ cw
      _ = 32*L*D.card := by ring
      _ ≤ _ := few
  have w : 4*(P ∪ W).card ≤ t := by have := card_union_le P W; omega
  let R (Y X : Finset (Fin (2*(p+t)))) := ∃ S ∈ F, ∃ T ∈ F,
    X ⊆ S ∧ S ⊆ T ∧ (T \ X).card ≤ 4*L ∧ 2*L ≤ (T \ S).card ∧
    2*((T \ S) ∩ Y).card = (T \ S).card ∧
    ∃ A ∈ D, ∃ B ∈ D, A ⊆ B ∧ B \ A ⊆ T \ S ∧ (T \ S).card ≤ 2*(B \ A).card
  have good : ∀ Y : Finset (Fin (2*(p+t))), Y.card = p+t → P ∪ W ⊆ Y → ∃ X ∈ F, R Y X ∧ (Y ∩ X).card = k := by
    intro Y cy py
    obtain ⟨X,x,b,e⟩ := cover Y cy (subset_union_left.trans py)
    exact ⟨X,x,e,b⟩
  obtain ⟨G,_,ng,_,valid⟩ := win tp ht six lo hi F (P ∪ W) size w R good
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨Y,_,_,r,_,deny⟩ := valid X hx
  obtain ⟨S,s,T,u,xs,st,sx,l,hy,A,a,B,b,ab,sub,high⟩ := r
  have c : (B \ A).card ≤ 4*L := (card_le_card
    (sub.trans (sdiff_subset_sdiff (Subset.refl _) xs))).trans sx
  have inc : B \ A ⊆ (T \ S) ∩ (P ∪ W) := subset_inter sub ((allW A a B b ab c).trans subset_union_right)
  have := card_le_card inc
  have := deny S s T u xs st sx l hy
  omega
