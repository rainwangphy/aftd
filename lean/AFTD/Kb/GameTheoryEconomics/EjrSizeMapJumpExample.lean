import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrUnitSizeMap
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_size_map_jump_example

Topic: social_choice   Node: d33b15fe2d41

Provenance: helper lemma. OP-22, IN-3737. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the single-size theorem in arXiv:1407.8269 Theorem 10, the fixed-size reconfiguration problem in arXiv:2504.15157 and the open ranking question in arXiv:2612.35194. Experiments 98103 and 98105, tool ejr_size_frontier. See state/campaigns/ejr_committee_monotone_chain_exists/maps.md.

Take one voter approving candidates 0 and 1 out of 0,1,2,3. The target size is four on sets containing candidate 0 and two otherwise. This map is monotone, bounded by four, and increases by at most two per insertion. Some committee has the assigned size and satisfies EJR. Yet there is a set of its assigned size whose normalized score strictly exceeds that of every EJR committee of its assigned size. The score is the harmonic number of the voter’s hit count minus the harmonic number of committee size.
-/

namespace EJRSizeMap
open Finset
def smallA : Fin 1 → Finset (Fin 4) := fun _ => {0,1}
def target (W : Finset (Fin 4)) : ℕ := if 0 ∈ W then 4 else 2
lemma fullOnly (V : Finset (Fin 4)) (ok : is_ejr_committee smallA (target V) V) :
    V = univ := by
  by_cases h : 0 ∈ V
  · apply eq_of_subset_of_card_le (subset_univ _)
    rw [ok.1,target,if_pos h]
    decide
  have e : target V = 2 := if_neg h
  have coh : is_ejr_cohesive_group smallA (target V) 2 univ := by
    rw [e]
    unfold is_ejr_cohesive_group smallA
    decide
  obtain ⟨i,_,hit⟩ := ok.2 2 (by decide) univ coh
  have eq : smallA i ∩ V = smallA i :=
    eq_of_subset_of_card_le inter_subset_left ((by decide : ({0,1} : Finset (Fin 4)).card ≤ 2).trans hit)
  have mem : (0 : Fin 4) ∈ smallA i ∩ V := by rw [eq]; simp [smallA]
  exact (h (mem_inter.mp mem).2).elim
end EJRSizeMap
open EJRSizeMap Finset

theorem ejr_size_map_jump_example :
    Monotone EJRSizeMap.target ∧ (∀ W, EJRSizeMap.target W ≤ 4) ∧
    (∀ W c, EJRSizeMap.target (insert c W) ≤ EJRSizeMap.target W + 2) ∧
    (∃ W, is_ejr_committee EJRSizeMap.smallA (EJRSizeMap.target W) W) ∧
    ∃ W : Finset (Fin 4), EJRSizeMap.target W = W.card ∧
      ∀ V, is_ejr_committee EJRSizeMap.smallA (EJRSizeMap.target V) V → EJRSizeMap.net EJRSizeMap.smallA V < EJRSizeMap.net EJRSizeMap.smallA W := by
  refine ⟨?_,?_,?_,?_,{1,2},by decide,?_⟩
  · intro U V sub
    by_cases h : 0 ∈ U
    · simp [target,h,sub h]
    · simp only [target,if_neg h]; split <;> decide
  · intro W; unfold target; split <;> decide
  · intro W c; unfold target; split_ifs <;> decide
  · refine ⟨univ, by decide, ?_⟩
    intro r hr G coh
    have gm : G.card ≤ 1 := by simpa using card_le_univ G
    have gp := coh.1
    have hs := coh.2
    rw [show target univ = 4 from by decide] at gp
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.card by omega)
    refine ⟨i,hi,hs.trans (card_le_card ?_)⟩
    intro c hc
    exact mem_inter.mpr ⟨(mem_filter.mp hc).2 i hi,mem_univ _⟩
  · intro V ok
    rw [fullOnly V ok]
    have eq : smallA 0 ∩ {1,2} = {1} := by decide
    have size : ({1,2} : Finset (Fin 4)).card = 2 := by decide
    have a : (smallA 0).card = 2 := by decide
    simp only [net,EJRHarm.score,Fin.sum_univ_one,inter_univ,a,eq,card_singleton,
      card_univ,Fintype.card_fin,size,Nat.cast_one,one_mul]
    rw [show harmonic 4 = _ from harmonic_succ 3,
        show harmonic 3 = _ from harmonic_succ 2,
        show harmonic 2 = _ from harmonic_succ 1,
        show harmonic 1 = _ from harmonic_succ 0]
    norm_num [harmonic_zero]
