import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# mixed_manna_six_chore_obstruction

Topic: fair_division   Node: 4d70ad086f9e

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Obstruction to the high-level strict gain test used for ef1_po_mixed_manna_five_chores, without the hypothesis of terminal records.

On seven items there are three additive real valuations strictly positive for the final item and strictly negative for the first six. For each rotation i,j,k of 0,1,2 some allocation with an EF1 failure from i toward j pays i exactly −2 and k exactly −1. Every such failure paying k strictly above −2 pays i at most −2. Every allocation pays at least one agent at most −2. Nevertheless an allocation exists that is EF1 and Pareto efficient. EF1 permits at most one deletion in total from either compared bundle.
-/

namespace MannaSix
open Finset MixedManna MannaBoundary MannaSplit
set_option maxHeartbeats 6400000
set_option maxRecDepth 6000
abbrev I := Fin 3
abbrev G := Fin 7
abbrev A := G → I

def u : I → G → ℤ :=
  ![![-1,-1,-10,-10,-2,-2,5],![-2,-2,-1,-1,-10,-10,5],![-10,-10,-2,-2,-1,-1,5]]

noncomputable def v (i : I) (x : G) : ℝ := u i x
def z (X : A) (i j : I) := ∑ x ∈ allocation_bundle X j, u i x

def bad (X : A) (i j : I) :=
  z X i i < z X i j ∧ ∀ x ∈ allocation_bundle X i ∪ allocation_bundle X j,
    (∑ y ∈ (allocation_bundle X i).erase x, u i y) <
     ∑ y ∈ (allocation_bundle X j).erase x, u i y

def peak (w : Profile 7) (i j k : I) :=
  (∃ X, fails w X i j ∧ own w i X = -2 ∧ own w k X = -1) ∧
    (∀ X, fails w X i j → -2 < own w k X → own w i X ≤ -2)

def bound (X : A) (i j k : I) :=
  -2 < z X i i → -2 < z X k k → ¬ bad X i j

def test (X : A) :=
  (z X 0 0 ≤ -2 ∨ z X 1 1 ≤ -2 ∨ z X 2 2 ≤ -2) ∧
    bound X 0 1 2 ∧ bound X 1 2 0 ∧ bound X 2 0 1

set_option synthInstance.maxHeartbeats 160000 in
set_option synthInstance.maxSize 6000 in
lemma all : ∀ a b c d e f g, test ![a,b,c,d,e,f,g] := by
  unfold test bound bad
  decide +kernel

lemma checked (X : A) : test X := by
  have e : X = ![X 0,X 1,X 2,X 3,X 4,X 5,X 6] := by
    funext t; fin_cases t <;> rfl
  rw [e]; exact all _ _ _ _ _ _ _

lemma vf (X : A) (i j : I) : bad X i j ↔ fails v X i j := by
  simp only [bad,z,fails,value,v,← Int.cast_sum,Int.cast_lt]

lemma cast (X : A) (i : I) : own v i X = (z X i i : ℝ) := by
  simp only [own,value,v,z,Int.cast_sum]

lemma upper (i j k : I) (X : A) (a : bad X i j ∧ z X i i = -2 ∧ z X k k = -1)
    (h : ∀ Y, bound Y i j k) : MannaSix.peak v i j k := by
  refine ⟨⟨X,(vf X i j).mp a.1,?_,?_⟩,?_⟩
  · simp only [cast,a.2.1]; norm_num
  · simp only [cast,a.2.2]; norm_num
  intro Y f g
  by_contra! p
  rw [cast] at p g
  exact h Y (by exact_mod_cast p) (by exact_mod_cast g) ((vf Y i j).mpr f)

def P : A := ![0,0,1,1,2,2,0]

lemma solution : fair v P ∧ efficient v P := by
  constructor
  · intro i j
    by_contra! e
    have h : ∀ s t, ¬ bad P s t := by unfold bad; decide +kernel
    exact h i j ((vf P i j).mpr e)
  apply mixed_manna_supported_is_efficient
  refine ⟨fun _ => 1,fun _ => zero_lt_one,fun x j => ?_⟩
  simp only [one_mul,v]
  exact_mod_cast (show ∀ y s, u s y ≤ u (P y) y by decide +kernel) x j

end MannaSix

open MannaSix MannaBoundary MixedManna Finset

theorem mixed_manna_six_chore_obstruction :
    ∃ w : Fin 3 → Fin 7 → ℝ,
      (∀ i x, if x = 6 then 0 < w i x else w i x < 0) ∧
      MannaSix.peak w 0 1 2 ∧ MannaSix.peak w 1 2 0 ∧ MannaSix.peak w 2 0 1 ∧
      (∀ X, ∃ i, own w i X ≤ -2) ∧ ∃ X, fair w X ∧ efficient w X := by
  refine ⟨v,?_,?_,?_,?_,?_,P,solution⟩
  · have h : ∀ i x, if x = 6 then 0 < u i x else u i x < 0 := by decide +kernel
    intro i x
    simpa [v] using h i x
  · exact upper 0 1 2 ![0,0,2,2,2,2,2] (by unfold bad; decide +kernel)
      (fun Y => (checked Y).2.1)
  · exact upper 1 2 0 ![0,0,1,1,0,0,0] (by unfold bad; decide +kernel)
      (fun Y => (checked Y).2.2.1)
  · exact upper 2 0 1 ![1,1,1,1,2,2,1] (by unfold bad; decide +kernel)
      (fun Y => (checked Y).2.2.2)
  intro X
  rcases (checked X).1 with h|h|h
  · exact ⟨0,by rw [MannaSix.cast]; exact_mod_cast h⟩
  · exact ⟨1,by rw [MannaSix.cast]; exact_mod_cast h⟩
  · exact ⟨2,by rw [MannaSix.cast]; exact_mod_cast h⟩
