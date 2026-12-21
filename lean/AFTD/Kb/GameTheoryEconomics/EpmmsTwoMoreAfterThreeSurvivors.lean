import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeActiveDividers
import AFTD.Kb.GameTheoryEconomics.EpmmsTightFamilyResidual
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Supp

/-!
# epmms_two_more_after_three_survivors

Topic: fair_division   Node: f958f30e8e4a

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

Suppose exact EPMMS fails. Fix a matchable tight block of tagged bundles R that occurs in some full partition, and three voters i,j,k outside its neighborhood. For each of these voters assume that every residual acceptance lifts, meaning that in every partition retaining R each unfrozen bundle satisfactory toward every unfrozen part is accepted for the full instance. Then at least two further voters lie outside both the neighborhood of R and the chosen triple.
-/

set_option maxHeartbeats 3000000
open E3130 Finset
namespace E3130
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {R : Finset (Slot n m)}
def liftsAt (u : Fin n → Fin m → ℝ) (R : Finset (Slot n m)) (i : Fin n) :=
  i ∉ nb (votes u) R ∧ ∀ y : Fin n → Goods m, part y → R ⊆ univ.image (tag y) →
    ∀ a, tag y a ∉ R → (∀ b, tag y b ∉ R → ok (u i) (y a) (y b)) → takes u i (y a)

def remaining (u : Fin n → Fin m → ℝ) (R Q : Finset (Slot n m)) :=
  (∃ y, part y ∧ R ⊆ univ.image (tag y) ∧ univ.image (tag y) \ R = Q) ∧
  ∀ b ∈ Q, (residual (votes u) R b).Nonempty

lemma kept_tag {x y : Fin n → Goods m} {B : Finset (Slot n m)}
    (bx : B ⊆ univ.image (tag x)) (fix : ∀ k, tag x k ∈ B → y k = x k) :
    B ⊆ univ.image (tag y) := by
  intro b hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (bx hb)
  exact mem_image.mpr ⟨k,hk,tag_eq (fix _ hb)⟩

lemma recut_rest (hu : ∀ i g, 0 ≤ u i g) {i : Fin n} (si : liftsAt u R i)
    {x : Fin n → Goods m} (hx : part x) (rx : R ⊆ univ.image (tag x))
    (F : Finset (Slot n m)) (fp : F ⊆ univ.image (tag x) \ R)
    (fs : ∀ b ∈ F, (residual (votes u) R b).Nonempty)
    (lo : ∀ b ∈ F, ∀ c ∈ univ.image (tag x) \ R,
      c ∉ F → i ∉ residual (votes u) R c → slotWorth u i b ≤ slotWorth u i c) :
    ∃ Q, remaining u R Q ∧ F ⊆ Q ∧ ∀ b ∈ Q, b ∉ F → i ∈ residual (votes u) R b := by
  classical
  obtain ⟨t,low,high⟩ : ∃ t : ℝ, (∀ b ∈ F, slotWorth u i b ≤ t) ∧
      ∀ c ∈ univ.image (tag x) \ R, c ∉ F → i ∉ residual (votes u) R c →
        t ≤ slotWorth u i c := by
    rcases F.eq_empty_or_nonempty with e|nf
    · refine ⟨0,by simp [e],fun c _ _ _ => ?_⟩
      exact sum_nonneg fun a _ => hu i a
    obtain ⟨b,hb,mx⟩ := exists_max_image _ (slotWorth u i) nf
    exact ⟨_,mx,lo b hb⟩
  let D := residual (votes u) R
  let G := univ.filter fun k => tag x k ∈ R ∨ tag x k ∈ F ∨ slotWorth u i (tag x k) < t
  have g (k) : k ∈ G ↔ tag x k ∈ R ∨ tag x k ∈ F ∨ slotWorth u i (tag x k) < t := by simp [G]
  obtain ⟨y,hy,fy,ty,oa⟩ := epmms_minimum_squares_divider (u i) (hu i) x hx G t
    (fun k kg => le_of_not_gt fun lt => kg ((g k).mpr (.inr (.inr lt))))
  have ry := kept_tag rx (y:=y) (fun k rk => fy k ((g k).mpr (.inl rk)))
  let Q := univ.image (tag y) \ R
  have fq : F ⊆ Q := by
    have keep := kept_tag (fp.trans sdiff_subset) (y:=y)
      (fun k fk => fy k ((g k).mpr (.inr (.inl fk))))
    exact fun b hb => mem_sdiff.mpr ⟨keep hb,(mem_sdiff.mp (fp hb)).2⟩
  have acc (b) (hb : b ∈ Q) (bf : b ∉ F) : i ∈ D b := by
    obtain ⟨ym,br⟩ := mem_sdiff.mp hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp ym
    by_cases ag : a ∈ G
    · rw [tag_eq (fy _ ag)] at br bf ⊢
      have lt := ((g a).mp ag).resolve_left br
      have xb : tag x a ∈ univ.image (tag x) \ R :=
        mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),br⟩
      by_contra no
      exact (lt.resolve_left bf).not_ge (high _ xb bf no)
    refine mem_sdiff.mpr ⟨voter.mpr (si.2 y hy ry a br ?_),si.1⟩
    intro k kr
    by_cases kg : k ∈ G
    · rw [tag_eq (fy _ kg)] at kr
      have lowk : worth (u i) (y k) ≤ t := by
        rw [fy _ kg]
        exact (((g k).mp kg).resolve_left kr).elim (low _) (fun lt => lt.le)
      exact epmms_ok_of_value _ _ _ (lowk.trans (ty _ ag))
        (hy.1 _ _ (by rintro rfl; contradiction))
    exact oa _ ag _ kg
  refine ⟨Q,⟨⟨y,hy,ry,rfl⟩,?_⟩,fq,acc⟩
  intro b hb
  by_cases bf : b ∈ F
  · exact fs b bf
  exact ⟨i,acc b hb bf⟩



noncomputable def restPool (u : Fin n → Fin m → ℝ) (R : Finset (Slot n m)) := by
  classical
  exact univ.filter (remaining u R)

lemma mem_rest {Q : Finset (Slot n m)} : Q ∈ restPool u R ↔ remaining u R Q := by
  classical
  simp [restPool]

lemma after_block (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u)
    (embed : ∃ x, part x ∧ R ⊆ univ.image (tag x))
    (rt : tightBlock (votes u) R)
    {A : Finset (Fin n)} (ha : A.Nonempty) (safe : ∀ i ∈ A, liftsAt u R i) :
    E3130.Local.system (residual (votes u) R) (slotWorth u) (restPool u R) A := by
  classical
  refine ⟨?_,fun _ p => (mem_rest.mp p).2,?_,?_⟩
  · obtain ⟨x,hx,rx⟩ := embed
    obtain ⟨i,hi⟩ := ha
    obtain ⟨Q,q,_⟩ := recut_rest hu (safe _ hi) hx rx ∅ (empty_subset _)
      (by simp) (by simp)
    exact ⟨Q,mem_rest.mpr q⟩
  · intro Q hq hall
    obtain ⟨⟨x,hx,rx,rfl⟩,sp⟩ := mem_rest.mp hq
    have supp : univ.image (tag x) ∈ pool u := by
      refine member_pool.mpr ⟨⟨x,hx,rfl⟩,?_⟩
      intro b hb
      by_cases br : b ∈ R
      · have h := rt.2.1 {b} (singleton_subset_iff.mpr br)
        simpa [nb,card_pos] using h
      obtain ⟨i,hi⟩ := sp b (mem_sdiff.mpr ⟨hb,br⟩)
      exact ⟨i,(mem_sdiff.mp hi).1⟩
    have h := append_hall rt.2.1 hall
    rw [union_sdiff_of_subset rx] at h
    exact nohall bad _ supp h
  intro Q hq i hi F fq lo
  obtain ⟨⟨x,hx,rx,rfl⟩,sp⟩ := mem_rest.mp hq
  obtain ⟨Y,y,fy,cut⟩ := recut_rest hu (safe _ hi) hx rx F fq
    (fun b hb => sp b (fq hb)) lo
  exact ⟨Y,mem_rest.mpr y,fy,cut⟩

end E3130

theorem epmms_two_more_after_three_survivors {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (R : Finset (Slot n m))
    (embed : ∃ x, part x ∧ R ⊆ univ.image (tag x))
    (rt : tightBlock (votes u) R)
    (i j k : Fin n) (si : liftsAt u R i) (sj : liftsAt u R j) (sk : liftsAt u R k) :
    2 ≤ ((univ \ nb (votes u) R) \ {i,j,k}).card := by
  classical
  let A : Finset (Fin n) := {i,j,k}
  have safe (a) (ha : a ∈ A) : liftsAt u R a := by
    simp only [A,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have g := after_block hu bad embed rt (show A.Nonempty from ⟨i,by simp [A]⟩) safe
  obtain ⟨P,p,U,up,s⟩ := epmms_three_active_dividers g i j k
    (by simp [A]) (by simp [A]) (by simp [A])
  have gt := posgap up (g.fails _ p)
  let d := residual (votes u) R
  let H := univ \ nb (votes u) R
  have full : nb d P = H := by
    obtain ⟨⟨x,hx,rx,rfl⟩,_⟩ := mem_rest.mp p
    unfold d H
    rw [res_nb]
    refine Subset.antisymm (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)) ?_
    intro a ha
    obtain ⟨b,okb,_⟩ := fav u hu x hx a
    have ab : a ∈ votes u (tag x b) := voter.mpr okb
    have na := (mem_sdiff.mp ha).2
    have br : tag x b ∉ R := fun h => na (incl h ab)
    exact mem_sdiff.mpr ⟨incl (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),br⟩) ab,na⟩
  have eq : P.card = H.card := by
    obtain ⟨⟨x,hx,rx,rfl⟩,_⟩ := mem_rest.mp p
    unfold H
    rw [card_sdiff_of_subset rx,card_image_of_injective _ (tag_inj _),
      card_sdiff_of_subset (subset_univ _)]
    have eg := rt.2.2
    unfold gap at eg
    omega
  have less : U.card < P.card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨up.1,fun e => ?_⟩
    change 0 < (U.card : ℤ) - (nb d U).card at gt
    rw [e,full] at gt
    omega
  have sub : A ⊆ H := s.trans ((E3130.mono d up.1).trans (subset_of_eq full))
  change 2 ≤ (H \ A).card
  rw [card_sdiff_of_subset sub]
  have le : A.card ≤ (nb d U).card := card_le_card s
  change 0 < (U.card : ℤ) - (nb d U).card at gt
  omega
