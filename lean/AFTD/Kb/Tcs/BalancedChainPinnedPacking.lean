import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainSplicePacking
import AFTD.Kb.Tcs.BalancedChainSplice
import AFTD.Kb.Tcs.BalancedChainPinnedAvoid
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_pinned_packing

Topic: combinatorics   Node: 5422d916e2ea

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

Let d=p+t with p prime and pin t positive and t negative labels disjointly in a universal balanced-chain family on 2d labels. Suppose at each even rank 2i in the window l ≤ i ≤ u ≤ d every family member S of that size satisfies 0 < i − |P ∩ S| < p where P is the pinned positive set. Then there are p saturated chains serving possibly different balanced extensions of the pins with pairwise distinct sets at each such rank.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_pinned_packing {p t d : ℕ} [Fact p.Prime]
    (hd : d = p+t) {l u : ℕ} (lu : l ≤ u) (ud : u ≤ d)
    (F : Finset (Finset (Fin (2*d))))
    (cover : ∀ Y : Finset (Fin (2*d)), Y.card = d →
      ∃ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A ∧
        ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
          i.val ≤ 2*(A i ∩ Y).card + 1 ∧ 2*(A i ∩ Y).card ≤ i.val + 1)
    (P Q : Finset (Fin (2*d))) (cp : P.card = t) (cq : Q.card = t) (dis : Disjoint P Q)
    (interior : ∀ S ∈ F, l ≤ S.card / 2 → S.card / 2 ≤ u → S.card % 2 = 0 →
      (P ∩ S).card < S.card / 2 ∧ S.card / 2 < (P ∩ S).card + p) :
    let valid := fun w : Finset (Fin (2*d)) × (Fin (2*d+1) → Finset (Fin (2*d))) =>
      w.1.card = d ∧ P ⊆ w.1 ∧ Disjoint Q w.1 ∧ Monotone w.2 ∧
      ∀ i, w.2 i ∈ F ∧ (w.2 i).card = i.val ∧
        i.val ≤ 2*(w.2 i ∩ w.1).card + 1 ∧ 2*(w.2 i ∩ w.1).card ≤ i.val + 1
    let step := fun (w : Finset (Fin (2*d)) × (Fin (2*d+1) → Finset (Fin (2*d)))) (i : ℕ) =>
      w.2 ⟨min (2*i) (2*d),by omega⟩
    ∃ f : Fin p → Finset (Fin (2*d)) × (Fin (2*d+1) → Finset (Fin (2*d))),
      (∀ i, valid (f i)) ∧ ∀ j, l ≤ j → j ≤ u → Function.Injective (fun i => step (f i) j) := by
  intro valid step
  refine balanced_chain_splice_packing lu valid step (fun S => S.card/2) ?_ ?_
    (balanced_chain_pinned_avoid hd ud F cover P Q cp cq dis interior)
  · intro a ha i _ hi
    have card := (ha.2.2.2.2 ⟨min (2*i) (2*d),by omega⟩).2.1
    change (step a i).card = min (2*i) (2*d) at card
    omega
  intro a b ha hb i _ hi meet
  obtain ⟨c,hc,early,late⟩ := balanced_chain_splice F P Q a b ha hb i (by omega) meet
  exact ⟨c,hc,fun j _ hj => early j hj,fun j hj _ => late j hj⟩
