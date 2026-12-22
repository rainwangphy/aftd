import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsActiveSparseCircuits
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoMoreAfterThreeSurvivors
import AFTD.Kb.GameTheoryEconomics.EpmmsTightFamilyResidual
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeActiveDividers
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimalMissingGroup
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak

/-!
# epmms_reserved_sparse_circuits

Topic: fair_division   Node: 90b991717b83

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

Assume no exact EPMMS allocation. Reserve a matchable tight family R in a supported partition. Suppose everyone outside its neighborhood except possibly r can lift every residual acceptance through R. Some group A of at least four remaining voters excluding r has the following property for each j in A. There is a supported partition containing R and a disjoint family X of at most n−|R|−3 slots. Ignoring supporters of R, X is minimally deficient, supported by A and missed by j and two others of A.
-/

set_option maxHeartbeats 3000000
open E3130 Finset

theorem epmms_reserved_sparse_circuits {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (bad : ¬ Sol u) (R : Finset (Slot n m)) (r : Fin n)
    (embed : ∃ P ∈ pool u, R ⊆ P)
    (hr : halls (votes u) R) (eq : (nb (votes u) R).card = R.card)
    (lift : ∀ i, i ≠ r → i ∉ nb (votes u) R → liftsAt u R i) :
    ∃ A ⊆ (univ \ nb (votes u) R).erase r, 4 ≤ A.card ∧
      ∀ j ∈ A, ∃ P ∈ pool u, R ⊆ P ∧ ∃ X ⊆ P \ R,
        E3130.Small.circuit (residual (votes u) R) X ∧ X.card + R.card + 3 ≤ n ∧
        E3130.Project.supports (residual (votes u) R) A X ∧
        j ∉ nb (residual (votes u) R) X ∧
        2 ≤ (A.erase j \ nb (residual (votes u) R) X).card := by
  classical
  let d := residual (votes u) R
  let H := univ \ nb (votes u) R
  have cardH : H.card = n - R.card := by
    unfold H
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,eq]
  obtain ⟨P,p,rp⟩ := embed
  obtain ⟨⟨x,hx,ex⟩,_⟩ := member_pool.mp p
  have rx := rp.trans (subset_of_eq ex.symm)
  have pc : P.card = n := by
    rw [← ex,card_image_of_injective _ (tag_inj _),card_univ,Fintype.card_fin]
  have two : 2 ≤ H.card := by
    by_contra! low
    have cp : (P \ R).card = H.card := by
      rw [card_sdiff_of_subset rp,pc,cardH]
    have full : H ⊆ nb d (P \ R) := by
      intro a ha
      obtain ⟨b,okb,_⟩ := fav u hu x hx a
      have ab : a ∈ votes u (tag x b) := voter.mpr okb
      have na := (mem_sdiff.mp ha).2
      have br : tag x b ∉ R := fun h => na (incl h ab)
      have bp : tag x b ∈ P := ex ▸ mem_image_of_mem _ (mem_univ _)
      exact incl (mem_sdiff.mpr ⟨bp,br⟩) (mem_sdiff.mpr ⟨ab,na⟩)
    have hall : halls d (P \ R) := by
      intro Y ys
      rcases eq_or_ssubset_of_subset ys with rfl|lt
      · exact cp.trans_le (card_le_card full)
      have le := card_lt_card lt
      omega
    have h := append_hall hr hall
    rw [union_sdiff_of_subset rp] at h
    exact nohall bad _ p h
  have count : H.card ≤ (H.erase r).card + 1 := by
    by_cases rh : r ∈ H
    · exact (card_erase_add_one rh).symm.le
    rw [erase_eq_of_notMem rh]
    omega
  have act : (H.erase r).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := act

  have toPool (Q) (h : Q ∈ restPool u R) : R ∪ Q ∈ pool u := by
    obtain ⟨⟨y,hy,ry,rfl⟩,sp⟩ := mem_rest.mp h
    rw [union_sdiff_of_subset ry]
    refine member_pool.mpr ⟨⟨y,hy,rfl⟩,?_⟩
    intro b hb
    by_cases br : b ∈ R
    · exact (member_pool.mp p).2 _ (rp br)
    obtain ⟨a,ha⟩ := sp b (mem_sdiff.mpr ⟨hb,br⟩)
    exact ⟨a,(mem_sdiff.mp ha).1⟩
  have sys : E3130.Local.system d (slotWorth u) (restPool u R) (H.erase r) := by
    refine ⟨?_,fun _ q => (mem_rest.mp q).2,?_,?_⟩
    · obtain ⟨Q,q,_⟩ := recut_rest hu (lift i (mem_erase.mp hi).1 (mem_sdiff.mp (mem_erase.mp hi).2).2) hx rx ∅
        (empty_subset _) (by simp) (by simp)
      exact ⟨Q,mem_rest.mpr q⟩
    · intro Q q hall
      exact nohall bad _ (toPool _ q) (append_hall hr hall)
    intro Q q a ha F fq low
    obtain ⟨⟨y,hy,ry,rfl⟩,sp⟩ := mem_rest.mp q
    obtain ⟨Z,z,fz,cut⟩ := recut_rest hu (lift a (mem_erase.mp ha).1 (mem_sdiff.mp (mem_erase.mp ha).2).2) hy ry F fq
      (fun b hb => sp b (fq hb)) low
    exact ⟨Z,mem_rest.mpr z,fz,cut⟩
  have allQ (Q) (q : Q ∈ restPool u R) : nb d Q = H ∧ Q.card = H.card := by
    obtain ⟨⟨y,hy,ry,rfl⟩,_⟩ := mem_rest.mp q
    constructor
    · unfold d H
      rw [res_nb]
      refine Subset.antisymm (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)) ?_
      intro a ha
      obtain ⟨b,okb,_⟩ := fav u hu y hy a
      have ab : a ∈ votes u (tag y b) := voter.mpr okb
      have na := (mem_sdiff.mp ha).2
      have br : tag y b ∉ R := fun h => na (incl h ab)
      exact mem_sdiff.mpr ⟨incl (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),br⟩) ab,na⟩
    rw [card_sdiff_of_subset ry,card_image_of_injective _ (tag_inj _),
      card_univ,Fintype.card_fin,cardH]
  obtain ⟨A,sa,le,h⟩ := epmms_active_sparse_circuits H (H.erase r) sys ⟨i,hi⟩ allQ count
  refine ⟨A,sa,le,fun j hj => ?_⟩
  obtain ⟨Q,q,X,xq,cx,lx,sp,jx,low⟩ := h _ hj
  refine ⟨_,toPool Q q,subset_union_left,X,?_,cx,by omega,sp,jx,low⟩
  obtain ⟨⟨y,hy,ry,rfl⟩,_⟩ := mem_rest.mp q
  rwa [union_sdiff_of_subset ry]
