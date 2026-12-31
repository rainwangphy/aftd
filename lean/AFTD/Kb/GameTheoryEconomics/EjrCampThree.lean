import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrThreeCampPublic
import AFTD.Kb.GameTheoryEconomics.EjrCampMixed
import AFTD.Kb.GameTheoryEconomics.EjrCampAllowance
import AFTD.Kb.GameTheoryEconomics.EjrCampClock

/-!
# ejr_camp_three

Topic: social_choice   Node: 5b2d72f811f5

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Partition a nonempty electorate into three parts ordered by size, with candidates shared across parts unanimous on each part they touch. If each part has a nested strict quota plan with its unanimous candidates removed, so does the electorate with the original ballots.
-/

open Finset EJRCamp

set_option maxHeartbeats 900000

theorem ejr_camp_three {n m : ℕ} {A : Fin n → Finset (Fin m)}
    {S X Y Z : Finset (Fin n)}
    (pos : 0 < S.card) (part : S = X ∪ Y ∪ Z)
    (size : S.card = X.card + Y.card + Z.card)
    (ab : Y.card ≤ X.card) (bc : Z.card ≤ Y.card)
    (xy : cross A X Y) (xz : cross A X Z) (yz : cross A Y Z)
    (ix : ready (fun i => A i \ common A X) X)
    (iy : ready (fun i => A i \ common A Y) Y)
    (iz : ready (fun i => A i \ common A Z) Z) : ready A S := by
  classical
  obtain ⟨P,mp,ok⟩ := ejr_three_camp_public (common A X) (common A Y) (common A Z) ab bc
    (by omega)
  have extend (B : Finset (Fin n)) (h : B.card ≤ S.card)
      (inside : ready (fun i => A i \ common A B) B) :=
    ejr_camp_allowance (A:=A) pos h (common A B) (fun i ib _ hc => (mem_filter.mp hc).2 i ib)
      inside univ (subset_univ _) (fun _ _ => subset_univ _) (quota S.card B.card)
      (mono _ _) (fun _ _ => min_le_left _ _) P mp
  obtain ⟨V,mv,v⟩ := extend X (by omega) ix
  obtain ⟨W,mw,w⟩ := extend Y (by omega) iy
  obtain ⟨R,mr,r⟩ := extend Z (by omega) iz
  let U k := P k ∪ V k ∪ W k ∪ R k
  refine ⟨U,fun _ _ h => union_subset_union (union_subset_union
    (union_subset_union (mp h) (mv h)) (mw h)) (mr h),?_⟩
  intro k km
  have bill := ok k km
  dsimp only at bill
  rw [← size] at bill
  obtain ⟨sum,all3,both,nxt,last⟩ := bill
  obtain ⟨vx,_,xs⟩ := v k km
  obtain ⟨wy,_,ys⟩ := w k km
  obtain ⟨rz,_,zs⟩ := r k km
  constructor
  · have inc : U k ⊆ P k ∪ (V k \ P k) ∪ (W k \ P k) ∪ (R k \ P k) := by
      intro c hc
      simp only [U,mem_union,mem_sdiff] at hc ⊢
      tauto
    exact (card_le_card inc).trans ((card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add le_rfl vx)) wy)) rz).trans sum))
  intro l hl G gs a d
  have upgrade {T : Finset (Fin m)} (sub : T ⊆ U k)
      (rep : ∃ i ∈ G, l ≤ (A i ∩ T).card) : ∃ i ∈ G, l ≤ (A i ∩ U k).card := by
    obtain ⟨i,ig,u⟩ := rep
    exact ⟨i,ig,u.trans (card_le_card (inter_subset_inter_left sub))⟩
  by_cases x : G ⊆ X
  · exact upgrade (by unfold U; grind) (xs l hl G x a d)
  by_cases y : G ⊆ Y
  · exact upgrade (by unfold U; grind) (ys l hl G y a d)
  by_cases z : G ⊆ Z
  · exact upgrade subset_union_right (zs l hl G z a d)
  exact upgrade (by unfold U; grind) (ejr_camp_mixed pos part xy xz yz
    (P k) all3 both nxt last l G gs x y z a d)
