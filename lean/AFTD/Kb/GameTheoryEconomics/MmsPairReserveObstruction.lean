import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_pair_reserve_obstruction

Topic: fair_division   Node: 42fe5c57ddec

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/pivot.md, experiments 76652,76658. Extends the (4,3,1) case of arXiv:2502.05141 Theorem 3. Compare arXiv:2612.31277 §4.

On four goods there exist disjoint classes D,E and three monotone self-dual rules X,Y,Z with supports the whole ground set,D,E respectively. Both X with Y and X with Z admit disjoint wins. Every pair of disjoint wins, the first for X and the second for either Y or Z, uses the entire ground set.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsPivot
open Finset
def loner (S : Finset (Fin 4)) := (0 : Fin 4) ∈ S
def leaves : Finset (Fin 4) := {1,2,3}
def tip (S : Finset (Fin 4)) := leaves ⊆ S ∨ (0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S ∨ 3 ∈ S))
def vote (S : Finset (Fin 4)) := 2 ≤ (leaves ∩ S).card

set_option synthInstance.maxSize 4096 in
theorem split_tip : mms_self_dual univ tip := by
  unfold mms_self_dual tip
  decide +kernel
theorem split_vote : mms_self_dual leaves vote := by
  unfold mms_self_dual vote
  decide +kernel
theorem stuck :
    ∀ S T : Finset (Fin 4), tip S → (loner T ∨ vote T) → Disjoint S T → S ∪ T = univ := by
  unfold tip loner vote
  decide +kernel
end MmsPivot

theorem mms_pair_reserve_obstruction :
    ∃ (D E : Finset (Fin 4)) (X Y Z : Finset (Fin 4) → Prop),
      Disjoint D E ∧ mms_self_dual Finset.univ X ∧ mms_self_dual D Y ∧ mms_self_dual E Z ∧
      (∃ S T, X S ∧ Y T ∧ Disjoint S T) ∧ (∃ S T, X S ∧ Z T ∧ Disjoint S T) ∧
      ∀ S T, X S → (Y T ∨ Z T) → Disjoint S T → S ∪ T = Finset.univ := by
  open MmsPivot Finset in
    refine ⟨{0},leaves,tip,loner,vote,by decide,split_tip,?_,split_vote,
      ⟨leaves,{0},?_,?_,by decide⟩,⟨{0,1},{2,3},?_,?_,by decide⟩,stuck⟩
    · exact ⟨fun _ _ s m => s m,fun S => by simp [loner]⟩
    all_goals simp only [tip,loner,vote] <;> decide
