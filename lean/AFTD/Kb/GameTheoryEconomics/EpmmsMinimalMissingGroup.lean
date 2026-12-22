import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoMissingFromDesignatedPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeActiveDividers
import AFTD.Kb.GameTheoryEconomics.EpmmsThreeVoterDescent
import AFTD.Kb.GameTheoryEconomics.EpmmsFirstFailingExtension
import AFTD.Kb.GameTheoryEconomics.EpmmsUpperRecutSystem
import AFTD.Kb.GameTheoryEconomics.EpmmsExtremalHallObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoDividersInPeak
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall
import AFTD.Kb.Tcs.F

/-!
# epmms_minimal_missing_group

Topic: fair_division   Node: a632495db0d2

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

Suppose a finite upper redivision system has no peak meeting every voter of a specified nonempty set S. Then some group A of at least four members of S has the following property for each j in A. There is a family supported by A with a peak covering exactly the members of A other than j within A, containing a deficient subfamily missing at least two more members of A.
-/

set_option maxHeartbeats 3000000
open E3130 Finset
namespace E3130.Project
variable {I B : Type} [DecidableEq I] [DecidableEq B]
  {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
  {P Q : Finset B} {S : Finset I}

def supports (d : B → Finset I) (S : Finset I) (P : Finset B) :=
  ∀ b ∈ P, ∃ i ∈ S, i ∈ d b
noncomputable def restrictTo (d : B → Finset I) (C : Finset (Finset B)) (S : Finset I) := by
  classical
  exact C.filter (supports d S)
omit [DecidableEq I] [DecidableEq B] in
lemma restricted : P ∈ restrictTo d C S ↔ P ∈ C ∧ supports d S P := by
  classical
  simp [restrictTo]

lemma localSystem (g : recuts d v C) (ne : S.Nonempty) :
    E3130.Local.system d v (restrictTo d C S) S := by
  refine ⟨?_,fun _ p => g.supported _ (restricted.mp p).1,
    fun _ p => g.fails _ (restricted.mp p).1,?_⟩
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨P,p⟩ := g.exists_family
    obtain ⟨Q,q,_,all⟩ := E3130.redraw g p i ∅ (empty_subset _) (by simp [lowerBlock])
    exact ⟨Q,restricted.mpr ⟨q,fun b hb => ⟨i,hi,all _ hb (by simp)⟩⟩⟩
  intro P p i hi F fp low
  obtain ⟨pp,sp⟩ := restricted.mp p
  obtain ⟨Q,q,fq,new⟩ := g.cut P pp i F fp low
  refine ⟨Q,restricted.mpr ⟨q,?_⟩,fq,new⟩
  intro b hb
  by_cases bf : b ∈ F
  · exact sp b (fp bf)
  exact ⟨i,hi,new _ hb bf⟩

def reached (d : B → Finset I) (C : Finset (Finset B)) (S : Finset I) :=
  ∃ P ∈ restrictTo d C S, ∃ T, peak d P T ∧ S ⊆ nb d T

lemma atMostThree [Fintype B] (g : recuts d v C) (ne : S.Nonempty)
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
  obtain ⟨P,p,T,pt,st⟩ := epmms_three_active_dividers (localSystem g ne) i j k hi hj hk
  exact ⟨P,p,T,pt,h.trans st⟩
end E3130.Project
open E3130.Project

theorem epmms_minimal_missing_group {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    {d : B → Finset I} {v : I → B → ℝ} {C : Finset (Finset B)}
    (g : recuts d v C) (S : Finset I) (ne : S.Nonempty)
    (miss : ¬ ∃ P ∈ C, ∃ T, peak d P T ∧ S ⊆ nb d T) :
    ∃ A ⊆ S, 4 ≤ A.card ∧ ∀ j ∈ A, ∃ P ∈ C, supports d A P ∧
      ∃ T, peak d P T ∧ A.erase j ⊆ nb d T ∧ j ∉ nb d T ∧
      ∃ X ⊆ T, 0 < gap d X ∧ 2 ≤ (A.erase j \ nb d X).card := by
  classical
  let E := S.powerset.filter fun A => A.Nonempty ∧ ¬ reached d C A
  have sn : S ∈ E := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,?_⟩
    rintro ⟨P,p,T,pt,st⟩
    exact miss ⟨P,(restricted.mp p).1,T,pt,st⟩
  obtain ⟨A,hA,mn⟩ := exists_min_image E Finset.card ⟨S,sn⟩
  obtain ⟨ah,an,no⟩ := mem_filter.mp hA
  have sa := mem_powerset.mp ah
  have le : 4 ≤ A.card := by
    by_contra! lt
    exact no (atMostThree g an (by omega))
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
    exact localSystem g an
  obtain ⟨P,p,T,pt,st,z⟩ := epmms_two_missing_from_designated_peak D j ga
    (by omega) init avoidj
  exact ⟨P,(restricted.mp p).1,(restricted.mp p).2,T,pt,st,avoidj _ p _ pt st,z⟩
