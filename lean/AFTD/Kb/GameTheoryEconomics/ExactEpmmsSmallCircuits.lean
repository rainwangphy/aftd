import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsReservedSparseCircuits
import AFTD.Kb.GameTheoryEconomics.EpmmsActiveSparseCircuits
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimalMissingGroup
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoMoreAfterThreeSurvivors
import AFTD.Kb.GameTheoryEconomics.EpmmsTightFamilyResidual
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.GameTheoryEconomics.EpmmsEquivOfTakes
import AFTD.Kb.GameTheoryEconomics.EpmmsPeakForcesHighFailure
import AFTD.Kb.GameTheoryEconomics.EpmmsCandidateRedivide
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.IsAlphaEpmmsGoods
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# exact_epmms_small_circuits

Topic: fair_division   Node: 821dbd724765

Provenance: original. Related work: OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

Fix any exceptional voter r in a nonnegative additive instance. For each group A of at least four other voters suppose one can choose j in A as follows. In each partition where every tagged slot is accepted by someone, test every minimal Hall violation Y with at most n−3 slots that j and at least two other members of A reject in its entirety. At most one slot B in Y is accepted by someone in A and is the middle of an obstruction for a voter other than r rejecting all of Y. An obstruction consists of disjoint bundles D,B,C of strictly increasing value with at least three goods in B, D rejected, failure from D toward B and B toward C, but satisfaction from D toward C. Different slots can use different voters and witnesses. Then an exact EPMMS allocation exists.
-/

set_option maxHeartbeats 3000000
open E3130 Finset
namespace E3130.Small
variable {n m : ℕ} {u : Fin n → Fin m → ℝ} {R X Y : Finset (Slot n m)}

def exposed (u : Fin n → Fin m → ℝ) (r : Fin n) (Y : Finset (Slot n m)) (b : Slot n m) :=
  ∃ i, i ≠ r ∧ i ∉ nb (votes u) Y ∧ ∃ A C, ¬ takes u i A ∧ barrier (u i) A b.2 C

def clear (u : Fin n → Fin m → ℝ) (r : Fin n) (R : Finset (Slot n m)) :=
  ∀ b ∈ R, ¬ exposed u r R b

variable {r : Fin n}
lemma lift_clear (hu : ∀ i g, 0 ≤ u i g) (safe : clear u r R)
    (i : Fin n) (ir : i ≠ r) (ni : i ∉ nb (votes u) R) : liftsAt u R i := by
  refine ⟨ni,?_⟩
  intro y hy _ a _ h
  by_contra ra
  have loc (k) (bad : ¬ ok (u i) (y a) (y k)) : tag y k ∈ R :=
    Classical.byContradiction fun kr => bad (h k kr)
  have rej (k) (bad : ¬ ok (u i) (y a) (y k)) : ¬ takes u i (y k) :=
    fun w => ni (incl (loc k bad) (voter.mpr w))
  obtain ⟨b,c,w⟩ := epmms_obstructing_triple u i (hu i) y hy a ra rej
  exact safe _ (loc b w.2.2.2.2.2.2.1) ⟨i,ir,ni,_,_,ra,w⟩

lemma combine (hr : halls (votes u) R) (eq : (nb (votes u) R).card = R.card)
    (dx : Disjoint R X) (cx : circuit (residual (votes u) R) X) :
    ∃ Y ⊆ R ∪ X, X ⊆ Y ∧ circuit (votes u) Y := by
  have pos : 0 < gap (votes u) (R ∪ X) := by
    have less := cx.1
    unfold gap
    rw [card_union_of_disjoint dx,nb_union,union_comm (nb _ R),← card_sdiff_add_card,← res_nb,eq]
    omega
  obtain ⟨Y,ys,cy⟩ := minimal pos
  refine ⟨Y,ys,?_,cy⟩
  intro z zx
  by_contra zy
  have sub : Y ⊆ R ∪ X.erase z := by
    intro b hb
    rcases mem_union.mp (ys hb) with hr'|hx'
    · exact mem_union_left _ hr'
    exact mem_union_right _ (mem_erase.mpr ⟨fun e => zy (e ▸ hb),hx'⟩)
  exact cy.1.not_ge (append_hall hr (deletion cx zx).1 Y sub)

lemma extend (hr : halls (votes u) R) (eq : (nb (votes u) R).card = R.card)
    (safe : clear u r R) (dx : Disjoint R X) (cx : circuit (residual (votes u) R) X)
    (sp : ∀ b ∈ X, (residual (votes u) R b).Nonempty)
    (ys : Y ⊆ R ∪ X)
    (one : ∀ b ∈ X, exposed u r Y b → ∀ c ∈ X, exposed u r Y c → b = c) :
    ∃ Z ⊆ R ∪ X, halls (votes u) Z ∧ (nb (votes u) Z).card = Z.card ∧
      clear u r Z ∧ R.card < Z.card := by
  obtain ⟨b,bx⟩ := card_pos.mp (Nat.zero_lt_of_lt cx.1)
  obtain ⟨z,zx,okz⟩ : ∃ z ∈ X, ∀ c ∈ X.erase z, ¬ exposed u r Y c := by
    by_cases risk : ∃ a ∈ X, exposed u r Y a
    · obtain ⟨a,ax,ea⟩ := risk
      refine ⟨a,ax,fun c hc ec => ?_⟩
      exact (mem_erase.mp hc).1 (one c (mem_erase.mp hc).2 ec a ax ea)
    exact ⟨b,bx,fun c hc ec => risk ⟨c,(mem_erase.mp hc).2,ec⟩⟩
  obtain ⟨he,ce,ne,_⟩ := deletion cx zx
  have dz := dx.mono_right (erase_subset z X)
  have same : nb (votes u) (R ∪ X) = nb (votes u) (R ∪ X.erase z) := by
    rw [nb_union,nb_union]
    rw [res_nb,res_nb] at ne
    ext a
    have e := Finset.ext_iff.mp ne a
    simp only [mem_sdiff,mem_union] at e ⊢
    tauto
  refine ⟨R ∪ X.erase z,union_subset_union (Subset.refl _) (erase_subset _ _),
    append_hall hr he,?_,?_,?_⟩
  · rw [nb_union,union_comm (nb _ R),← card_sdiff_add_card,← res_nb,
      card_union_of_disjoint dz,eq,ce,add_comm]
  · rintro c hc ⟨i,ir,ni,A,C,ra,w⟩
    rw [← same] at ni
    rcases mem_union.mp hc with cr|cx'
    · exact safe c cr ⟨i,ir,fun h => ni (E3130.mono _ subset_union_left h),A,C,ra,w⟩
    exact okz c cx' ⟨i,ir,fun h => ni (E3130.mono _ ys h),A,C,ra,w⟩
  rw [card_union_of_disjoint dz,← ce,ne]
  exact Nat.lt_add_of_pos_right (card_pos.mpr ((sp b bx).mono (incl bx)))

def risk (u : Fin n → Fin m → ℝ) (r : Fin n) (A : Finset (Fin n))
    (Y : Finset (Slot n m)) (b : Slot n m) :=
  (∃ a ∈ A, a ∈ votes u b) ∧ exposed u r Y b

end E3130.Small
open E3130.Small

theorem exact_epmms_small_circuits {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (r : Fin n)
    (h : ∀ A ⊆ univ.erase r, 4 ≤ A.card → ∃ j ∈ A, ∀ P ∈ pool u, ∀ Y ⊆ P,
      Y.card + 3 ≤ n → circuit (votes u) Y → j ∉ nb (votes u) Y →
      2 ≤ (A.erase j \ nb (votes u) Y).card →
      ∀ b ∈ Y, risk u r A Y b → ∀ c ∈ Y, risk u r A Y c → b = c) :
    ∃ σ : Fin m → Fin n, is_alpha_epmms_goods 1 u σ := by
  classical
  by_contra bad
  let E := univ.filter fun R : Finset (Slot n m) =>
    (∃ P ∈ pool u, R ⊆ P) ∧ halls (votes u) R ∧ (nb (votes u) R).card = R.card ∧
      E3130.Small.clear u r R
  have ane : E.Nonempty := by
    obtain ⟨P,p⟩ := (epmms_upper_recut_system u hu bad r).exists_family
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,⟨P,p,empty_subset _⟩,?_,?_,?_⟩⟩
    · intro Y hY
      simp [subset_empty.mp hY]
    · simp [nb]
    simp [E3130.Small.clear]
  obtain ⟨R,hR,mx⟩ := exists_max_image E Finset.card ane
  obtain ⟨embed,hr,eq,safe⟩ := (mem_filter.mp hR).2
  obtain ⟨A,sa,la,all⟩ := epmms_reserved_sparse_circuits u hu bad R r
    embed hr eq (lift_clear hu safe)
  obtain ⟨j,hj,test⟩ := h A (sa.trans (erase_subset_erase _ sdiff_subset)) la
  obtain ⟨P,p,rp,X,xp,cx,size,sp,jx,two⟩ := all j hj
  have dx : Disjoint R X := disjoint_sdiff.mono_right xp
  obtain ⟨Y,ys,xy,cy⟩ := combine hr eq dx cx
  have sub := union_subset rp (xp.trans sdiff_subset)
  have le := card_le_card ys
  rw [card_union_of_disjoint dx] at le
  have miss (i) (ia : i ∈ A) (ix : i ∉ nb (residual (votes u) R) X) :
      i ∉ nb (votes u) Y := by
    intro iy
    have ir := (mem_sdiff.mp (mem_erase.mp (sa ia)).2).2
    have iz := E3130.mono (votes u) ys iy
    rw [nb_union] at iz
    apply ix
    rw [res_nb]
    exact mem_sdiff.mpr ⟨(mem_union.mp iz).resolve_left ir,ir⟩
  have high : 2 ≤ (A.erase j \ nb (votes u) Y).card := by
    refine two.trans (card_le_card ?_)
    intro i hi
    obtain ⟨ia,ix⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨ia,miss i (mem_erase.mp ia).2 ix⟩
  have one := test P p Y (ys.trans sub) (by omega) cy (miss j hj jx) high
  have who (b) (hb : b ∈ X) : ∃ a ∈ A, a ∈ votes u b := by
    obtain ⟨a,ha,ab⟩ := sp b hb
    exact ⟨a,ha,(mem_sdiff.mp ab).1⟩
  have supp (b) (hb : b ∈ X) : (residual (votes u) R b).Nonempty := by
    obtain ⟨a,_,ab⟩ := sp b hb
    exact ⟨a,ab⟩
  obtain ⟨Z,zs,hz,ez,sz,large⟩ := E3130.Small.extend hr eq safe dx cx supp ys
    (fun b hb eb c hc ec => one b (xy hb) ⟨who _ hb,eb⟩ c (xy hc) ⟨who _ hc,ec⟩)
  exact large.not_ge (mx Z (mem_filter.mpr ⟨mem_univ _,⟨P,p,zs.trans sub⟩,hz,ez,sz⟩))
