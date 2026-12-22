import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoMissingFromDesignatedPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimalMissingGroup
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeActiveDividers
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.Tcs.F

/-!
# epmms_active_sparse_circuits

Topic: fair_division   Node: e1fd8d0555d7

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

Suppose a finite upper redivision system with active voters S has every family of size |H| supported with neighborhood H and failing Hall, and S is nonempty with |H| at most |S|+1. Then some subgroup A of at least four active voters has the following property for each j in A. A family contains a minimal Hall violation of size at most |H|−3, supported by A but missing j and at least two other members of A.
-/

set_option maxHeartbeats 3000000
open E3130 Finset
namespace E3130.Small
variable {B I : Type} [DecidableEq B] [DecidableEq I] {d : B → Finset I}
    {v : I → B → ℝ} {C : Finset (Finset B)}

lemma missing {H : Finset I} {P T : Finset B} (g : ¬ halls d P) (pt : peak d P T)
    (full : nb d P = H) (eq : P.card = H.card) : (nb d T).card + 2 ≤ H.card := by
  have lt := posgap pt g
  unfold gap at lt
  have l : T.card < P.card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨pt.1,fun e => ?_⟩
    rw [e,full] at lt
    omega
  omega

def circuit (d : B → Finset I) (X : Finset B) :=
  (nb d X).card < X.card ∧ ∀ Y ⊂ X, Y.card ≤ (nb d Y).card

omit [DecidableEq B] in
lemma minimal {T : Finset B} (bad : 0 < gap d T) :
    ∃ X ⊆ T, circuit d X := by
  classical
  let E := T.powerset.filter fun X => (nb d X).card < X.card
  unfold gap at bad
  obtain ⟨X,hx,minX⟩ := exists_min_image E Finset.card (show E.Nonempty from
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by omega⟩⟩)
  obtain ⟨xt,smallX⟩ := mem_filter.mp hx
  have sub := mem_powerset.mp xt
  refine ⟨X,sub,smallX,fun Y y => ?_⟩
  by_contra! fail
  exact (card_lt_card y).not_ge (minX Y (mem_filter.mpr
    ⟨mem_powerset.mpr (y.1.trans sub),fail⟩))

lemma deletion {X : Finset B} (cx : circuit d X) {z : B} (zx : z ∈ X) :
    halls d (X.erase z) ∧ (nb d (X.erase z)).card = (X.erase z).card ∧
    nb d (X.erase z) = nb d X ∧ (nb d X).card + 1 = X.card := by
  have he := card_erase_add_one zx
  have lt := cx.1
  have le := cx.2 _ (erase_ssubset zx)
  have sub := E3130.mono d (erase_subset z X)
  have lo := card_le_card sub
  exact ⟨fun _ ys => cx.2 _ (Finset.ssubset_of_subset_of_ssubset ys (erase_ssubset zx)),
    by omega,eq_of_subset_of_card_le sub (by omega),by omega⟩


end E3130.Small
open E3130.Small

namespace E3130.Project
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
  {P Q : Finset B} {S : Finset I}

lemma localSub {A : Finset I} (g : E3130.Local.system d v C A) (sa : S ⊆ A) (ne : S.Nonempty) :
    E3130.Local.system d v (restrictTo d C S) S := by
  refine ⟨?_,fun _ p => g.supported _ (restricted.mp p).1,
    fun _ p => g.fails _ (restricted.mp p).1,?_⟩
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨P,p⟩ := g.exists_family
    obtain ⟨Q,q,_,all⟩ := E3130.Local.redraw g p i (sa hi) ∅ (empty_subset _) (by simp [lowerBlock])
    exact ⟨Q,restricted.mpr ⟨q,fun b hb => ⟨i,hi,all _ hb (by simp)⟩⟩⟩
  intro P p i hi F fp low
  obtain ⟨pp,sp⟩ := restricted.mp p
  obtain ⟨Q,q,fq,new⟩ := g.cut P pp i (sa hi) F fp low
  refine ⟨Q,restricted.mpr ⟨q,?_⟩,fq,new⟩
  intro b hb
  by_cases bf : b ∈ F
  · exact sp b (fp bf)
  exact ⟨i,hi,new _ hb bf⟩

lemma localTriple [Fintype B] {A : Finset I} (g : E3130.Local.system d v C A) (sa : S ⊆ A) (ne : S.Nonempty)
    (small : S.card ≤ 3) : reached d C S := by
  have cover : ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, S ⊆ ({i,j,k} : Finset I) := by
    obtain ⟨i,hi⟩ := ne
    rcases (S.erase i).eq_empty_or_nonempty with h|⟨j,hj⟩
    · exact ⟨i,hi,i,hi,i,hi,by
        intro x hx
        by_cases e : x = i
        · simp [e]
        have hh := mem_erase.mpr ⟨e,hx⟩
        rw [h] at hh
        contradiction⟩
    have js := (mem_erase.mp hj).2
    rcases ((S.erase i).erase j).eq_empty_or_nonempty with h|⟨k,hk⟩
    · exact ⟨i,hi,j,js,j,js,by
        intro x hx
        by_cases e : x = i
        · simp [e]
        by_cases f : x = j
        · simp [f]
        have hh := mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,hx⟩⟩
        rw [h] at hh
        contradiction⟩
    have ks := (mem_erase.mp (mem_erase.mp hk).2).2
    have kj := (mem_erase.mp hk).1
    have ki := (mem_erase.mp (mem_erase.mp hk).2).1
    have ji := (mem_erase.mp hj).1
    have sub : ({i,j,k} : Finset I) ⊆ S :=
      insert_subset hi (insert_subset js (singleton_subset_iff.mpr ks))
    have eq := eq_of_subset_of_card_le sub (by simpa [ji.symm,ki.symm,kj.symm] using small)
    exact ⟨i,hi,j,js,k,ks,subset_of_eq eq.symm⟩
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := cover
  obtain ⟨P,p,T,pt,st⟩ := epmms_three_active_dividers (localSub g sa ne) i j k hi hj hk
  exact ⟨P,p,T,pt,h.trans st⟩
end E3130.Project
open E3130.Project

theorem epmms_active_sparse_circuits {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    (H S : Finset I) (g : E3130.Local.system d v C S) (ne : S.Nonempty)
    (all : ∀ P ∈ C, nb d P = H ∧ P.card = H.card)
    (num : H.card ≤ S.card + 1) :
    ∃ A ⊆ S, 4 ≤ A.card ∧ ∀ j ∈ A, ∃ P ∈ C, ∃ X ⊆ P,
      circuit d X ∧ X.card + 3 ≤ H.card ∧ supports d A X ∧
      j ∉ nb d X ∧ 2 ≤ (A.erase j \ nb d X).card := by
  classical
  let E := S.powerset.filter fun A => A.Nonempty ∧ ¬ reached d C A
  have sn : S ∈ E := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,?_⟩
    rintro ⟨P,p,T,pt,st⟩
    have pp := (restricted.mp p).1
    have b := E3130.Small.missing (g.fails _ pp) pt (all _ pp).1 (all _ pp).2
    have le := card_le_card st
    omega
  obtain ⟨A,hA,mn⟩ := exists_min_image E Finset.card ⟨S,sn⟩
  obtain ⟨ah,an,no⟩ := mem_filter.mp hA
  have sa := mem_powerset.mp ah
  have le : 4 ≤ A.card := by
    by_contra! lt
    exact no (localTriple g sa an (by omega))
  refine ⟨A,sa,le,fun j hj => ?_⟩
  let D := A.erase j
  have da : D ⊆ A := erase_subset _ _
  have de : D.card + 1 = A.card := card_erase_add_one hj
  have rd : reached d C D := by
    by_contra fail
    have h := mn D (mem_filter.mpr
      ⟨mem_powerset.mpr (da.trans sa),card_pos.mp (by omega),fail⟩)
    omega
  have init : ∃ P ∈ restrictTo d C A, ∃ T, peak d P T ∧ D ⊆ nb d T := by
    obtain ⟨P,p,T,pt,st⟩ := rd
    obtain ⟨pp,sp⟩ := restricted.mp p
    refine ⟨P,restricted.mpr ⟨pp,?_⟩,T,pt,st⟩
    intro b hb
    obtain ⟨i,hi,ib⟩ := sp b hb
    exact ⟨i,da hi,ib⟩
  have q : insert j D = A := insert_erase hj
  have avoidj (P) (p : P ∈ restrictTo d C A) (T) (pt : peak d P T)
      (st : D ⊆ nb d T) (jt : j ∈ nb d T) : False :=
    no ⟨P,p,T,pt,(subset_of_eq q.symm).trans (insert_subset jt st)⟩
  have ga : E3130.Local.system d v (restrictTo d C A) (insert j D) := by
    rw [q]
    exact localSub g sa an
  obtain ⟨P,p,T,pt,st,Z,zt,hz,two⟩ := epmms_two_missing_from_designated_peak D j ga
    (by omega) init avoidj
  obtain ⟨X,xz,cx⟩ := E3130.Small.minimal hz
  have pp := (restricted.mp p).1
  have xt := xz.trans zt
  have xp := xt.trans pt.1
  have left := two.trans (card_le_card (sdiff_subset_sdiff (Subset.refl D) (E3130.mono d xz)))
  refine ⟨P,pp,X,xp,cx,?_,fun b hb => (restricted.mp p).2 b (xp hb),
    fun jx => avoidj _ p _ pt st (E3130.mono _ xt jx),left⟩
  have missingTwo := left.trans (card_le_card (sdiff_subset_sdiff st (Subset.refl _)))
  rw [card_sdiff_of_subset (E3130.mono d xt)] at missingTwo
  have b := E3130.Small.missing (g.fails _ pp) pt (all _ pp).1 (all _ pp).2
  obtain ⟨z,zh⟩ := card_pos.mp (Nat.zero_lt_of_lt cx.1)
  have h := (deletion cx zh).2.2.2
  omega
