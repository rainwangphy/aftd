import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainTrialWindows
import AFTD.Kb.Tcs.BalancedChainTrialScale
import AFTD.Kb.Tcs.BalancedChainRandomHits
import AFTD.Kb.Tcs.BalancedChainDifferenceSupport

/-!
# balanced_chain_large_trial

Topic: combinatorics   Node: a58bec68b877

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The two-list construction is in §§2 and 6.

When the product widths of a trial are positive with sum at most dD and D is sufficiently large with D ≤ Hd, the zero labels of an eight-coloring can be supplemented by at most D/H labels on average to prevent any serving pair of nested trajectories, in the multiplied formulation.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_large_trial (H : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] {d D : ℕ},
    M ≤ D → D ≤ H*d →
    ∀ A B : ℕ → Finset (Finset α),
    (∀ i ≤ d, 0 < (A i).card * (B i).card) →
    (∑ i ∈ range (d+1), (A i).card * (B i).card) ≤ d*D →
    ∃ U : (α → Fin 8) → Finset α, H * (∑ f, (U f).card) ≤ D * Fintype.card (α → Fin 8) ∧
      ∀ f, ∀ Y : Finset α, (∀ x, f x = 0 → x ∈ Y) → U f ⊆ Y →
        ∀ a b : ℕ → Finset α, Monotone a → Monotone b → Disjoint (a d) (b d) →
        (∀ i ≤ d, a i ∈ A i ∧ b i ∈ B i) →
        (∀ i j, i < j → j ≤ d →
          (a j \ a i).card = j-i ∧ (b j \ b i).card = j-i ∧
          ((a j \ a i) ∩ Y).card + ((b j \ b i) ∩ Y).card ≤ j-i) → False := by
  classical
  obtain ⟨M,mp,scale⟩ := balanced_chain_trial_scale H
  refine ⟨M,mp,?_⟩
  intro α _ _ d D md big A B pos cost
  obtain ⟨L,lp,ld,ex,area⟩ := scale d D md big
  obtain ⟨s,t,ends,_,P,Q,ord,width⟩ :=
    balanced_chain_trial_windows A B lp (N := 1) (by decide) ld pos cost
  let i := s 0
  let j := t 0
  obtain ⟨lo,hi,jd⟩ := ends 0
  change i+L ≤ j at lo
  change j ≤ i + 32*L at hi
  change j ≤ d at jd
  obtain ⟨pi,qi⟩ := width 0 i (by simp [i])
  obtain ⟨pj,qj⟩ := width 0 j (by simp [j])
  let w := max (P i).card (P j).card
  have ww : w*w ≤ 16*D := by
    unfold w
    rcases le_total (P i).card (P j).card with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨W,cw,sub⟩ := balanced_chain_difference_support (P i ∪ P j) (32*L)
  have size : H*(W.card+1) ≤ D := by
    have cap : (P i ∪ P j).card ≤ 2*w := by
      apply (card_union_le _ _).trans
      unfold w
      omega
    exact (Nat.mul_le_mul_left H (Nat.add_le_add_right
      (cw.trans (Nat.mul_le_mul_right _ cap)) 1)).trans (area w ww)
  let E := (((Q i) ×ˢ (Q j)).image (fun z => z.2 \ z.1)).filter
    (fun S => L ≤ S.card)
  have ec : E.card * 7^L ≤ 8^L := by
    have ce : E.card ≤ (16*D)^2 := by
      apply (card_filter_le _ _).trans
      apply card_image_le.trans
      rw [card_product,pow_two]
      exact Nat.mul_le_mul qi qj
    exact (Nat.mul_le_mul_right _ ce).trans ex
  obtain ⟨U,cu,hit⟩ := balanced_chain_random_hits E L lp (fun _ h => (mem_filter.mp h).2) ec
  refine ⟨fun f => W ∪ U f,?_,?_⟩
  · have le : (∑ f, (W ∪ U f).card) ≤ (W.card+1)*Fintype.card (α → Fin 8) := by
      apply (sum_le_sum (fun f _ => card_union_le W (U f))).trans
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,add_mul,one_mul,
        mul_comm (Fintype.card (α → Fin 8)) W.card]
      exact Nat.add_le_add_left cu _
    exact (Nat.mul_le_mul_left H le).trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ size)
  intro f Y hf hu a b ma mb _ mem bal
  obtain ⟨ai,bi⟩ := mem i (by omega)
  obtain ⟨aj,bj⟩ := mem j jd
  obtain ⟨ca,cb,c⟩ := bal i j (by omega) jd
  have left (u : ℕ → Finset α) (mu : Monotone u) (ui : u i ∈ P i)
      (uj : u j ∈ P j) (sz : (u j \ u i).card = j-i) :
      ((u j \ u i) ∩ Y).card = j-i := by
    have incl : u j \ u i ⊆ W := sub _ (mem_union_left _ ui) _
      (mem_union_right _ uj) (mu (by omega)) (by omega)
    rw [inter_eq_left.mpr (incl.trans (subset_union_left.trans hu)),sz]
  have right (v : ℕ → Finset α) (vi : v i ∈ Q i) (vj : v j ∈ Q j)
      (sz : (v j \ v i).card = j-i) : 0 < ((v j \ v i) ∩ Y).card := by
    have he : v j \ v i ∈ E := mem_filter.mpr ⟨mem_image.mpr
      ⟨(v i,v j),mem_product.mpr ⟨vi,vj⟩,rfl⟩,by omega⟩
    obtain ⟨x,hx,h⟩ := hit f _ he
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,h.elim (hf x) (fun g => hu (mem_union_right _ g))⟩⟩
  rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have := left a ma ai aj ca
    have := right b bi bj cb
    omega
  · have := left b mb bi bj cb
    have := right a ai aj ca
    omega
