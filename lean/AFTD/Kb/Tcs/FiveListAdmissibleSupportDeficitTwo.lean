import AFTD.Prelude
import AFTD.Kb.Tcs.FiveRowSymmetricMomentIntegerResidual
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks1
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks2
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks3
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks4
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks5
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks6
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks7
import AFTD.Kb.Tcs.FiveRowSymmetricMomentTermChecks8
import AFTD.Kb.Tcs.TransversalSymmetricSupportCertificateBound
import AFTD.Kb.Tcs.AdmissibleFiveRowSupportProfile
import AFTD.Kb.Tcs.FiveRowSupportWeight
import AFTD.Kb.Tcs.FiveRowMinimalCoverTable
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.FiveRowCertificateCorrections
import AFTD.Kb.Tcs.FiveRowCertificateCovers
import AFTD.Kb.Tcs.FiveRowCertificateOrbitRepresentatives

/-!
# five_list_admissible_support_deficit_two

Topic: combinatorics   Node: ceaa63507a5d

Provenance: original. Related work: Minimal-transversal support polynomials in arXiv:2612.00371v1, Theorem 7.11 and Conjecture 8.2.

For every real mass assignment x on subsets of five labeled rows satisfying admissible_five_row_support_profile, the value five_row_support_weight at x is at least two fifths.
-/

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked0 : checks desc reps perms raw0 hint0=true := five_row_symmetric_moment_term_checks_1.1
theorem checked1 : checks desc reps perms raw1 hint1=true := five_row_symmetric_moment_term_checks_1.2.1
theorem checked2 : checks desc reps perms raw2 hint2=true := five_row_symmetric_moment_term_checks_1.2.2.1
theorem checked3 : checks desc reps perms raw3 hint3=true := five_row_symmetric_moment_term_checks_1.2.2.2.1
theorem checked4 : checks desc reps perms raw4 hint4=true := five_row_symmetric_moment_term_checks_1.2.2.2.2.1
theorem checked5 : checks desc reps perms raw5 hint5=true := five_row_symmetric_moment_term_checks_1.2.2.2.2.2.1
theorem checked6 : checks desc reps perms raw6 hint6=true := five_row_symmetric_moment_term_checks_1.2.2.2.2.2.2.1
theorem checked7 : checks desc reps perms raw7 hint7=true := five_row_symmetric_moment_term_checks_1.2.2.2.2.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked8 : checks desc reps perms raw8 hint8=true := five_row_symmetric_moment_term_checks_2.1
theorem checked9 : checks desc reps perms raw9 hint9=true := five_row_symmetric_moment_term_checks_2.2.1
theorem checked10 : checks desc reps perms raw10 hint10=true := five_row_symmetric_moment_term_checks_2.2.2.1
theorem checked11 : checks desc reps perms raw11 hint11=true := five_row_symmetric_moment_term_checks_2.2.2.2.1
theorem checked12 : checks desc reps perms raw12 hint12=true := five_row_symmetric_moment_term_checks_2.2.2.2.2.1
theorem checked13 : checks desc reps perms raw13 hint13=true := five_row_symmetric_moment_term_checks_2.2.2.2.2.2.1
theorem checked14 : checks desc reps perms raw14 hint14=true := five_row_symmetric_moment_term_checks_2.2.2.2.2.2.2.1
theorem checked15 : checks desc reps perms raw15 hint15=true := five_row_symmetric_moment_term_checks_2.2.2.2.2.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked16 : checks desc reps perms raw16 hint16=true := five_row_symmetric_moment_term_checks_3.1
theorem checked17 : checks desc reps perms raw17 hint17=true := five_row_symmetric_moment_term_checks_3.2.1
theorem checked18 : checks desc reps perms raw18 hint18=true := five_row_symmetric_moment_term_checks_3.2.2.1
theorem checked19 : checks desc reps perms raw19 hint19=true := five_row_symmetric_moment_term_checks_3.2.2.2.1
theorem checked20 : checks desc reps perms raw20 hint20=true := five_row_symmetric_moment_term_checks_3.2.2.2.2.1
theorem checked21 : checks desc reps perms raw21 hint21=true := five_row_symmetric_moment_term_checks_3.2.2.2.2.2.1
theorem checked22 : checks desc reps perms raw22 hint22=true := five_row_symmetric_moment_term_checks_3.2.2.2.2.2.2.1
theorem checked23 : checks desc reps perms raw23 hint23=true := five_row_symmetric_moment_term_checks_3.2.2.2.2.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked24 : checks desc reps perms raw24 hint24=true := five_row_symmetric_moment_term_checks_4.1
theorem checked25 : checks desc reps perms raw25 hint25=true := five_row_symmetric_moment_term_checks_4.2.1
theorem checked26 : checks desc reps perms raw26 hint26=true := five_row_symmetric_moment_term_checks_4.2.2.1
theorem checked27 : checks desc reps perms raw27 hint27=true := five_row_symmetric_moment_term_checks_4.2.2.2.1
theorem checked28 : checks desc reps perms raw28 hint28=true := five_row_symmetric_moment_term_checks_4.2.2.2.2.1
theorem checked29 : checks desc reps perms raw29 hint29=true := five_row_symmetric_moment_term_checks_4.2.2.2.2.2.1
theorem checked30 : checks desc reps perms raw30 hint30=true := five_row_symmetric_moment_term_checks_4.2.2.2.2.2.2.1
theorem checked31 : checks desc reps perms raw31 hint31=true := five_row_symmetric_moment_term_checks_4.2.2.2.2.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked32 : checks desc reps perms raw32 hint32=true := five_row_symmetric_moment_term_checks_5.1
theorem checked33 : checks desc reps perms raw33 hint33=true := five_row_symmetric_moment_term_checks_5.2.1
theorem checked34 : checks desc reps perms raw34 hint34=true := five_row_symmetric_moment_term_checks_5.2.2.1
theorem checked35 : checks desc reps perms raw35 hint35=true := five_row_symmetric_moment_term_checks_5.2.2.2.1
theorem checked36 : checks desc reps perms raw36 hint36=true := five_row_symmetric_moment_term_checks_5.2.2.2.2.1
theorem checked37 : checks desc reps perms raw37 hint37=true := five_row_symmetric_moment_term_checks_5.2.2.2.2.2.1
theorem checked38 : checks desc reps perms raw38 hint38=true := five_row_symmetric_moment_term_checks_5.2.2.2.2.2.2.1
theorem checked39 : checks desc reps perms raw39 hint39=true := five_row_symmetric_moment_term_checks_5.2.2.2.2.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked40 : checks desc reps perms raw40 hint40=true := five_row_symmetric_moment_term_checks_6.1
theorem checked41 : checks desc reps perms raw41 hint41=true := five_row_symmetric_moment_term_checks_6.2.1
theorem checked42 : checks desc reps perms raw42 hint42=true := five_row_symmetric_moment_term_checks_6.2.2.1
theorem checked43 : checks desc reps perms raw43 hint43=true := five_row_symmetric_moment_term_checks_6.2.2.2.1
theorem checked44 : checks desc reps perms raw44 hint44=true := five_row_symmetric_moment_term_checks_6.2.2.2.2.1
theorem checked45 : checks desc reps perms raw45 hint45=true := five_row_symmetric_moment_term_checks_6.2.2.2.2.2.1
theorem checked46 : checks desc reps perms raw46 hint46=true := five_row_symmetric_moment_term_checks_6.2.2.2.2.2.2.1
theorem checked47 : checks desc reps perms raw47 hint47=true := five_row_symmetric_moment_term_checks_6.2.2.2.2.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked48 : checks desc reps perms raw48 hint48=true := five_row_symmetric_moment_term_checks_7.1
theorem checked49 : checks desc reps perms raw49 hint49=true := five_row_symmetric_moment_term_checks_7.2.1
theorem checked50 : checks desc reps perms raw50 hint50=true := five_row_symmetric_moment_term_checks_7.2.2.1
theorem checked51 : checks desc reps perms raw51 hint51=true := five_row_symmetric_moment_term_checks_7.2.2.2.1
theorem checked52 : checks desc reps perms raw52 hint52=true := five_row_symmetric_moment_term_checks_7.2.2.2.2.1
theorem checked53 : checks desc reps perms raw53 hint53=true := five_row_symmetric_moment_term_checks_7.2.2.2.2.2.1
theorem checked54 : checks desc reps perms raw54 hint54=true := five_row_symmetric_moment_term_checks_7.2.2.2.2.2.2.1
theorem checked55 : checks desc reps perms raw55 hint55=true := five_row_symmetric_moment_term_checks_7.2.2.2.2.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem checked56 : checks desc reps perms raw56 hint56=true := five_row_symmetric_moment_term_checks_8.1
theorem checked57 : checks desc reps perms raw57 hint57=true := five_row_symmetric_moment_term_checks_8.2.1
theorem checked58 : checks desc reps perms raw58 hint58=true := five_row_symmetric_moment_term_checks_8.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem raw_eq : bias covers 10000000 4001000 ++ moves.flatMap (move rows) = allRaw := five_row_symmetric_moment_integer_residual.1
theorem residual_check : negativeMass (clean (project allRaw allHints)) = (-138) := five_row_symmetric_moment_integer_residual.2
theorem all_checked : checks desc reps perms allRaw allHints=true := by
  unfold allRaw allHints
  apply checks_append (checked0)
  apply checks_append (checked1)
  apply checks_append (checked2)
  apply checks_append (checked3)
  apply checks_append (checked4)
  apply checks_append (checked5)
  apply checks_append (checked6)
  apply checks_append (checked7)
  apply checks_append (checked8)
  apply checks_append (checked9)
  apply checks_append (checked10)
  apply checks_append (checked11)
  apply checks_append (checked12)
  apply checks_append (checked13)
  apply checks_append (checked14)
  apply checks_append (checked15)
  apply checks_append (checked16)
  apply checks_append (checked17)
  apply checks_append (checked18)
  apply checks_append (checked19)
  apply checks_append (checked20)
  apply checks_append (checked21)
  apply checks_append (checked22)
  apply checks_append (checked23)
  apply checks_append (checked24)
  apply checks_append (checked25)
  apply checks_append (checked26)
  apply checks_append (checked27)
  apply checks_append (checked28)
  apply checks_append (checked29)
  apply checks_append (checked30)
  apply checks_append (checked31)
  apply checks_append (checked32)
  apply checks_append (checked33)
  apply checks_append (checked34)
  apply checks_append (checked35)
  apply checks_append (checked36)
  apply checks_append (checked37)
  apply checks_append (checked38)
  apply checks_append (checked39)
  apply checks_append (checked40)
  apply checks_append (checked41)
  apply checks_append (checked42)
  apply checks_append (checked43)
  apply checks_append (checked44)
  apply checks_append (checked45)
  apply checks_append (checked46)
  apply checks_append (checked47)
  apply checks_append (checked48)
  apply checks_append (checked49)
  apply checks_append (checked50)
  apply checks_append (checked51)
  apply checks_append (checked52)
  apply checks_append (checked53)
  apply checks_append (checked54)
  apply checks_append (checked55)
  apply checks_append (checked56)
  apply checks_append (checked57)
  exact checked58
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset
theorem list_rows_index : ∀ r∈rows, ∃ i : Fin 5, (r.map desc).toFinset = classes.filter (fun S => i∈S) := five_row_minimal_cover_table.1
theorem list_rows_nodup : ∀ r∈rows, (r.map desc).Nodup := five_row_minimal_cover_table.2.1
theorem cover_table_nodup : (covers.map (selected desc)).Nodup := five_row_minimal_cover_table.2.2.1
theorem cover_table_minimal : ∀ t∈covers, (t.map desc).Nodup ∧ erasureTest univ (selected desc t)=true := five_row_minimal_cover_table.2.2.2
end FiveListSymmetricCertificate

namespace FiveListSymmetricCertificate
open Finset SymmetricSupportBound TransversalMoments
end FiveListSymmetricCertificate
namespace FiveListSymmetricCertificate
open SymmetricSupportBound TransversalMoments Finset
theorem certified_five_row_objective (x : Finset (Fin 5) → ℝ)
    (hx : ∀ S, 0≤ x S ∧ x S≤ 1)
    (hrows : ∀ i : Fin 5, ∑ S ∈ classes.filter (fun S => i∈S), x S=1)
    (had : ∀ S ∈ classes, ∀ T ∈ classes, S ∪ T = univ → x S*x T=0) :
    (2:ℝ)/5 ≤ psi univ (fun S => if S∈classes then x S else 0) := by
  classical
  let X (S : Finset (Fin 5)) := if S∈classes then x S else 0
  have bound (S) : 0≤ X S ∧ X S≤ 1 := by by_cases h : S∈classes <;> simp [X,h,hx]
  have hzero (S T) (h : S∪T=univ) : X S*X T=0 := by
    by_cases hs : S∈classes
    · by_cases ht : T∈classes
      · simpa [X,hs,ht] using had S hs T ht h
      · simp [X,ht]
    · simp [X,hs]
  have closed (g : RowPerm 5) (S) : label g S∈classes ↔ S∈classes := by simp [classes,label]
  have hn (i : Fin 5) : ∑ S ∈ classes.filter (fun S => i∈S), X S=1 := by
    rw [← hrows i]
    apply sum_congr rfl
    intro S hS
    simp [X,(mem_filter.mp hS).1]
  have hr (g : RowPerm 5) (r) (hrm : r∈rows) : (r.map (fun p => X (label g (desc p)))).sum=1 := by
    obtain ⟨i,hi⟩ := list_rows_index r hrm
    have h := row_renamed closed X hn g i
    rw [←hi,List.sum_toFinset _ (list_rows_nodup r hrm),List.map_map] at h
    exact h
  have hobj (g : RowPerm 5) : coverSum (fun p => X (label g (desc p))) covers ≤ psi univ X := by
    rw [← psi_invariant X g]
    apply certificate_le_psi univ (fun S => X (label g S)) (fun S => (bound _).1) desc _ covers
    · exact cover_table_nodup
    · exact cover_table_minimal
    · intro _ _ _ _
      rfl
  have h := transversal_symmetric_support_certificate_bound desc reps perms X bound hzero rows covers 10000000 4001000
    (by decide) (psi univ X) hr hobj moves allHints
    ((congrArg (fun ts => checks desc reps perms ts allHints=true) raw_eq).mpr all_checked)
  rw [raw_eq,residual_check] at h
  norm_num at h
  change (2:ℝ)/5 ≤ psi univ X
  linarith only [h]
end FiveListSymmetricCertificate

open FiveListSymmetricCertificate SymmetricSupportBound TransversalMoments Finset

theorem five_list_admissible_support_deficit_two (x : Finset (Fin 5) → ℝ) (hdom : admissible_five_row_support_profile x) : (2:ℝ)/5 ≤ five_row_support_weight x := by exact FiveListSymmetricCertificate.certified_five_row_objective x hdom.1 hdom.2.1 hdom.2.2
