import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWitnessOfCumulativeAreas
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# recaman_two_backward_heights_and_ordinary_return_can_fail

Topic: combinatorics   Node: 6ab149195501

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. Counterexample to an auxiliary matching conjecture.

There is a 38-step sign walk for which witnessed rises have no injective assignment to descents under the following rule. A rise can use its first subsequent return to its departure height, or an earlier descent inside a witness window departing at the same height as the rise or one level below it.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace RecamanReturnCut
def eligible {N : Nat} (u : Fin (N+1) → Int) (t d : Fin N) : Prop :=
  (t < d ∧ u d.castSucc = u t.castSucc+1 ∧ u d.succ = u t.castSucc ∧
    ∀ i : Fin N, t < i → i ≤ d → u t.castSucc < u i.castSucc) ∨
  (d < t ∧ u d.succ = u d.castSucc-1 ∧
    (u d.castSucc = u t.castSucc ∨ u d.castSucc = u t.castSucc-1) ∧
    ∃ s : Fin (N+1), finite_walk_witness u s t ∧ s.val ≤ d.val)

def height : Fin 39 → Int := ![0,1,2,1,2,3,2,1,2,1,0,-1,-2,-3,-4,-3,-2,-1,0,1,2,3,4,3,2,1,2,3,4,5,4,3,2,3,4,5,6,5,6]
def area : Fin 39 → Int := ![0,0,1,3,4,6,9,11,12,14,15,15,14,12,9,5,2,0,-1,-1,0,2,5,9,12,14,15,17,20,24,29,33,36,38,41,45,50,56,61]
def witnessSource : Fin 38 → Fin 39 := fun t => if t=19 then 0 else if t=25 then 10 else if t=27 then 24 else if t=32 then 9 else 30
def targets : Finset (Fin 38) := {19,25,27,32,37}
def pool : Finset (Fin 38) := {9,10,24,30}

theorem isWalk : finite_walk 38 height := by unfold finite_walk; decide +kernel
theorem stepArea : ∀ t : Fin 38, area t.succ=area t.castSucc+height t.castSucc := by decide +kernel
theorem exactly (t : Fin 38) (ht : t∈targets) (s : Fin 39) :
    finite_walk_witness height s t ↔ s=witnessSource t := by
  rw [recaman_witness_of_cumulative_areas height area stepArea]
  revert t s
  decide +kernel
theorem areRises : ∀ t ∈ targets, height t.succ=height t.castSucc+1 := by decide +kernel
theorem narrow : ∀ t ∈ targets, ∀ d : Fin 38,
    ((t < d ∧ height d.castSucc=height t.castSucc+1 ∧ height d.succ=height t.castSucc ∧
      ∀ i : Fin 38,t < i → i ≤ d → height t.castSucc < height i.castSucc) ∨
    (d < t ∧ height d.succ=height d.castSucc-1 ∧
      (height d.castSucc=height t.castSucc ∨ height d.castSucc=height t.castSucc-1) ∧
      (witnessSource t).val ≤ d.val)) → d∈pool := by decide +kernel
end RecamanReturnCut

open RecamanReturnCut

theorem recaman_two_backward_heights_and_ordinary_return_can_fail :
    ∃ u : Fin 39 → Int, finite_walk 38 u ∧
    ¬ ∃ f : Fin 38 → Fin 38,
      Set.InjOn f (finite_walk_witnessed_up_steps u : Set (Fin 38)) ∧
      ∀ t ∈ finite_walk_witnessed_up_steps u, RecamanReturnCut.eligible u t (f t) := by
  classical
  refine ⟨height,isWalk,?_⟩
  rintro ⟨f,hinj,good⟩
  have sub : targets ⊆ finite_walk_witnessed_up_steps height := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t,areRises t ht,witnessSource t,(exactly t ht _).mpr rfl⟩
  have small (t : Fin 38) (ht : t∈targets) : f t∈pool := by
    apply narrow t ht
    rcases good t (sub ht) with later | ⟨prior,down,level,s,valid,bound⟩
    · exact Or.inl later
    · rw [(exactly t ht s).mp valid] at bound
      exact Or.inr ⟨prior,down,level,bound⟩
  have restricted : Set.InjOn f (targets : Set (Fin 38)) :=
    fun _ ha _ hb h => hinj (sub ha) (sub hb) h
  have bound := Finset.card_le_card_of_injOn f small restricted
  have fewer : pool.card < targets.card := by decide
  omega
