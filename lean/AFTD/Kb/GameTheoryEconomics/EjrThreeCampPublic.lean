import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrThreeCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrCampClock

/-!
# ejr_three_camp_public

Topic: social_choice   Node: c5e522d7e01b

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

For three finite ballots A,B,C and weights a ≥ b ≥ c of positive sum there is a nested selection P satisfying all strict pair and triple requirements up to the corresponding common approval counts. Each prefix fits its budget even after adding the deficits of the three separate strict quotas.
-/

namespace EJRCamp
open Finset
variable {m : ℕ}
lemma pick (B : Finset (Fin m)) (q : ℕ → ℕ) (mq : Monotone q)
    (cap : ∀ k, q k ≤ B.card) :
    ∃ U : ℕ → Finset (Fin m), Monotone U ∧ ∀ k, k ≤ m → U k ⊆ B ∧ (U k).card = q k := by
  obtain ⟨U,mu,s⟩ := ejr_camp_slots q mq (fun _ => ∅) B (fun _ _ _ => le_rfl)
  refine ⟨U,mu,fun k km => ?_⟩
  obtain ⟨a,b,c⟩ := s k km
  simp only [sdiff_empty,inter_empty,card_empty,Nat.sub_zero] at c
  exact ⟨a,le_antisymm c ((min_eq_left (cap k)).symm.le.trans b)⟩

lemma combine {R X Y B P : Finset (Fin m)}
    (rx : Disjoint R X) (ry : Disjoint R Y) (xy : Disjoint X Y)
    (rb : R ⊆ B) (xb : X ⊆ B) (yb : Y ⊆ B)
    (rp : R ⊆ P) (xp : X ⊆ P) (yp : Y ⊆ P) :
    R.card + X.card + Y.card ≤ (B ∩ P).card := by
  have eq : (R ∪ X ∪ Y).card = R.card + X.card + Y.card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ry,xy⟩),card_union_of_disjoint rx]
  rw [← eq]
  exact card_le_card (subset_inter (union_subset (union_subset rb xb) yb)
    (union_subset (union_subset rp xp) yp))
end EJRCamp

open EJRCamp Finset
set_option maxHeartbeats 1400000

theorem ejr_three_camp_public {m a b c : ℕ} (A B C : Finset (Fin m)) (ab : b ≤ a)
    (bc : c ≤ b) (pos : 0 < a+b+c) :
    ∃ P : ℕ → Finset (Fin m), Monotone P ∧ ∀ k, k ≤ m →
      let N := a+b+c
      let i := (A ∩ P k).card
      let j := (B ∩ P k).card
      let l := (C ∩ P k).card
      (P k).card + (quota N a k-i) + (quota N b k-j) + (quota N c k-l) ≤ k ∧
      min k (A ∩ B ∩ C).card ≤ i ∧
      min (quota N (a+b) k) (A ∩ B).card ≤ i ∧
      min (quota N (a+c) k) (A ∩ C).card ≤ i ∧
      min (quota N (b+c) k) (B ∩ C).card ≤ max j l := by
  classical
  let D := A ∩ B ∩ C
  let X := (A ∩ B) \ D
  let Y := (A ∩ C) \ D
  let Z := (B ∩ C) \ D
  have du : D ⊆ A ∩ B := inter_subset_left
  have de : D ⊆ A ∩ C := by unfold D; grind
  have df : D ⊆ B ∩ C := by unfold D; grind
  obtain ⟨u,h,x,y,mu,mh,mx,my,ok⟩ :=
    ejr_three_camp_slots a b c D.card (A ∩ B).card (A ∩ C).card (B ∩ C).card
      ab bc pos (card_le_card du) (card_le_card de) (card_le_card df)
  obtain ⟨R,mR,r⟩ := pick D u mu (fun k => (ok k).1)
  obtain ⟨H,mH,f⟩ := pick X h mh (fun k => by
    unfold X; rw [card_sdiff_of_subset du]; exact (ok k).2.1)
  obtain ⟨E,mE,e⟩ := pick Y x mx (fun k => by
    unfold Y; rw [card_sdiff_of_subset de]; exact (ok k).2.2.1)
  obtain ⟨F,mF,s⟩ := pick Z y my (fun k => by
    unfold Z; rw [card_sdiff_of_subset df]; exact (ok k).2.2.2.1)
  let P k := R k ∪ H k ∪ E k ∪ F k
  refine ⟨P,fun _ _ t => union_subset_union (union_subset_union
    (union_subset_union (mR t) (mH t)) (mE t)) (mF t),?_⟩
  intro k km
  obtain ⟨rD,rk⟩ := r k km
  obtain ⟨hX,hk⟩ := f k km
  obtain ⟨eY,ek⟩ := e k km
  obtain ⟨fZ,fk⟩ := s k km
  have rh : Disjoint (R k) (H k) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hX b)).2 (rD a)
  have re : Disjoint (R k) (E k) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (eY b)).2 (rD a)
  have rf : Disjoint (R k) (F k) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (fZ b)).2 (rD a)
  have he : Disjoint (H k) (E k) := by
    rw [disjoint_left]; intro c u v; have i := hX u; have j := eY v; simp only [X,Y,D,mem_sdiff,mem_inter] at i j; tauto
  have hf : Disjoint (H k) (F k) := by
    rw [disjoint_left]; intro c u v; have i := hX u; have j := fZ v; simp only [X,Z,D,mem_sdiff,mem_inter] at i j; tauto
  have ef : Disjoint (E k) (F k) := by
    rw [disjoint_left]; intro c u v; have i := eY u; have j := fZ v; simp only [Y,Z,D,mem_sdiff,mem_inter] at i j; tauto
  have rp : R k ⊆ P k := by unfold P; grind
  have hp : H k ⊆ P k := by unfold P; grind
  have ep : E k ⊆ P k := by unfold P; grind
  have fp : F k ⊆ P k := by unfold P; grind
  have wa := combine (B:=A) rh re he (rD.trans (du.trans inter_subset_left))
    (hX.trans (sdiff_subset.trans inter_subset_left))
    (eY.trans (sdiff_subset.trans inter_subset_left)) rp hp ep
  have wb := combine (B:=B) rh rf hf (rD.trans (du.trans inter_subset_right))
    (hX.trans (sdiff_subset.trans inter_subset_right))
    (fZ.trans (sdiff_subset.trans inter_subset_left)) rp hp fp
  have wc := combine (B:=C) re rf ef (rD.trans (df.trans inter_subset_right))
    (eY.trans (sdiff_subset.trans inter_subset_right))
    (fZ.trans (sdiff_subset.trans inter_subset_right)) rp ep fp
  have p : (P k).card ≤ (R k).card+(H k).card+(E k).card+(F k).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _)
  rw [rk,hk,ek] at wa
  rw [rk,hk,fk] at wb
  rw [rk,ek,fk] at wc
  rw [rk,hk,ek,fk] at p
  obtain ⟨_,_,_,_,budget,first,second,third,last⟩ := ok k
  dsimp only [quota]
  refine ⟨?_,first.trans (by omega),second.trans (by omega),third.trans wa,last.trans ?_⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p (Nat.sub_le_sub_left wa _))
      (Nat.sub_le_sub_left wb _)) (Nat.sub_le_sub_left wc _)).trans budget
  omega
