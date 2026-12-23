import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsTwoTypeWins
import AFTD.Kb.GameTheoryEconomics.MmsStockWindows
import AFTD.Kb.GameTheoryEconomics.MmsCyclicCut
import AFTD.Kb.GameTheoryEconomics.MmsWindowRounding
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsSplit
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# mms_three_majority_wins

Topic: fair_division   Node: 594b952e3f2b

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For three types with d disjoint cut classes each, positive minority counts a,b, majority count c≥a+b, and a+b+c=d, the quotas can be met simultaneously when the majority winning rule is monotone.
-/

theorem mms_three_majority_wins {α ι : Type} [DecidableEq α] [Fintype α]
    {a b c d : ℕ} {W : ι → Finset α → Prop} {C : ι → Fin d → Finset α}
    (h : mms_cut_blocks W C) (i j l : ι) (hm : ∀ X Y, X ⊆ Y → W l X → W l Y)
    (ha : 0 < a) (hb : 0 < b) (hc : a+b ≤ c) (hn : a+b+c = d) :
    mms_pack_slots W ∅ Finset.univ
      (List.replicate a (i,false) ++ List.replicate b (j,false) ++ List.replicate c (l,false)) := by
  obtain ⟨x,y,hxy,hx,hy,h₁,h₂⟩ := mms_window_rounding ha hb
    (show 2*(a+b) ≤ d by omega)
  let r := max (a*y) (b*x)
  have hr : 2*r ≤ x*y := by
    rcases max_choice (a*y) (b*x) with e | e <;> dsimp [r] <;> rw [e]
    · rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hx
    · rw [← mul_assoc,mul_comm x y]
      exact Nat.mul_le_mul_right _ hy
  have hl : d*r < x*y*(d+1-c) := by
    rw [show d+1-c = a+b+1 by omega]
    rcases max_choice (a*y) (b*x) with e | e <;> dsimp [r] <;> rw [e]
    · calc
        _ = (d*a)*y := by ring
        _ < (x*(a+b+1))*y := Nat.mul_lt_mul_of_pos_right h₁ (by omega)
        _ = _ := by ring
    · calc
        _ = (d*b)*x := by ring
        _ < (y*(a+b+1))*x := Nat.mul_lt_mul_of_pos_right h₂ (by omega)
        _ = _ := by ring
  obtain ⟨X,Y,_,_,hdis,p,q,_⟩ := mms_pack_slots_split (mms_two_type_wins h i j hxy)
  obtain ⟨P,hP,dP,wP⟩ := mms_stock_windows p (show 0 < x by omega)
    (show 0 < y by omega) (show a ≤ x by omega) rfl (show a*y ≤ r from le_max_left ..)
  obtain ⟨Q,hQ,dQ,wQ⟩ := mms_stock_windows q (show 0 < y by omega)
    (show 0 < x by omega) (show b ≤ y by omega) (mul_comm x y) (show b*x ≤ r from le_max_right ..)
  refine mms_cyclic_cut h l hm (fun t => P t ∪ Q t) hr hl (by omega) ?_ ?_
  · intro t u ht hu
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨dP t u ht hu,Disjoint.mono (hP t) (hQ u) hdis⟩,
       Finset.disjoint_union_right.mpr ⟨Disjoint.mono (hQ t) (hP u) hdis.symm,dQ t u ht hu⟩⟩
  · exact fun t => mms_pack_slots_append (wP t) (wQ t) (Disjoint.mono (hP t) (hQ t) hdis)
