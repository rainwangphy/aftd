import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_nonnegative_residual_obstruction

Topic: fair_division   Node: d6624f1da1f1

Provenance: helper lemma. OP-13 campaign, experiment 79225. Limits on the choice of starting point in the exceptional chore restoration lemma.

For the two agents with additive integer rows (14,2,−5,−5,−5) and (7,4,−5,−5,−5), a nonnegative allocation exists. After adding a chore with respective costs 2 and 1 every allocation leaves someone negative. Extending any nonnegative starting allocation to either recipient gives a Pareto-dominated allocation.
-/

namespace MannaExtra
open Finset

def points (a : Fin 5 → Fin 2) (i : Fin 2) : ℤ :=
  let u : Fin 2 → Fin 5 → ℤ := ![![14,2,-5,-5,-5],![7,4,-5,-5,-5]]
  ∑ g : Fin 5, if a g = i then u i g else 0

def after (a : Fin 5 → Fin 2) (h i : Fin 2) : ℤ :=
  points a i - if i = h then (![2,1] : Fin 2 → ℤ) i else 0

def better (a : Fin 5 → Fin 2) (h : Fin 2) (b : Fin 5 → Fin 2) (k : Fin 2) : Prop :=
  (∀ i, after a h i ≤ after b k i) ∧ ∃ i, after a h i < after b k i

theorem classify : ∀ i j k l m : Fin 2, let a := ![i,j,k,l,m];
    (∀ t, 0 ≤ points a t) → i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ m = 0 := by
  decide +kernel

end MannaExtra
open MannaExtra

theorem mixed_manna_nonnegative_residual_obstruction :
    (∃ a, ∀ i, 0 ≤ MannaExtra.points a i) ∧
    (∀ a h, ∃ i, MannaExtra.after a h i < 0) ∧
    ∀ a, (∀ i, 0 ≤ MannaExtra.points a i) → ∀ h, ∃ b k, MannaExtra.better a h b k := by
  have he (a : Fin 5 → Fin 2) (ha : ∀ i, 0 ≤ points a i) :
      a = ![0,0,0,0,0] := by
    have h' : ![a 0,a 1,a 2,a 3,a 4] = a := by
      funext i
      fin_cases i <;> rfl
    have c := MannaExtra.classify (a 0) (a 1) (a 2) (a 3) (a 4)
    dsimp only at c
    rw [h'] at c
    obtain ⟨e,f,g,k,l⟩ := c ha
    funext i
    fin_cases i
    · exact e
    · exact f
    · exact g
    · exact k
    · exact l
  refine ⟨⟨![0,0,0,0,0], by decide +kernel⟩, ?_, ?_⟩
  · intro a h
    by_contra! hn
    have hp : ∀ i, 0 ≤ points a i := by
      intro i
      refine (hn i).trans ?_
      unfold MannaExtra.after
      apply sub_le_self
      split
      · fin_cases i <;> decide
      · exact le_rfl
    rw [he a hp] at hn
    fin_cases h
    · exact (by decide +kernel : ¬ ∀ i, 0 ≤ MannaExtra.after ![0,0,0,0,0] 0 i) hn
    · exact (by decide +kernel : ¬ ∀ i, 0 ≤ MannaExtra.after ![0,0,0,0,0] 1 i) hn
  · intro a ha h
    rw [he a ha]
    fin_cases h
    · refine ⟨![0,1,0,0,0],1,?_⟩
      unfold MannaExtra.better
      decide +kernel
    · refine ⟨![0,1,1,0,0],0,?_⟩
      unfold MannaExtra.better
      decide +kernel
