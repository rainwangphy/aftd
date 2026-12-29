import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1LabelledMaxima
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers

/-!
# ef1_midpoint_transfer

Topic: fair_division   Node: d6867cc3a26c

Provenance: helper lemma. For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

For n ordinary integer scores, suppose each slot in U has scores in two adjacent levels, with identical vectors on disjoint U members having the same lower level. Outside U the observers agree except on a family D with maximizing labels distinct on disjoint sets and equal across an erasure within D. A common score transfers every passing EF1 comparison to a single assignment on any n disjoint slots, against any disjoint rival.
-/

namespace EfLabels
open EfVacant EfEnvelope
variable {m n : ℕ}

/-- Scores on U are in adjacent levels with no conflict on disjoint pairs
at equal levels. The remaining disagreements have compatible labels. -/
def Split (v : Fin n → Bag m → ℕ) (l : Bag m → ℕ)
    (U D : Set (Bag m)) (c : Bag m → Fin n) :=
  (∀ x ∈ U, ∀ i, l x ≤ v i x ∧ v i x ≤ l x + 1) ∧
  (∀ x ∈ U, ∀ y ∈ U, Disjoint x y → l x = l y → ∀ i, v i x = v i y) ∧
  (∀ x, x ∉ U → x ∉ D → ∀ i j, v i x = v j x) ∧
  (∀ x ∈ D, ∀ i, v i x ≤ v (c x) x) ∧
  (∀ x ∈ D, ∀ y ∈ D, Disjoint x y → c x ≠ c y) ∧
  ∀ x ∈ D, ∀ y ∈ D, Short y x → c x = c y

end EfLabels

open EfLabels EfEnvelope EfVacant Finset in
theorem ef1_midpoint_transfer {m n : ℕ} (v : Fin n → Bag m → ℕ) (l : Bag m → ℕ)
    (U D : Set (Bag m)) (c : Bag m → Fin n) (splitV : Split v l U D c) :
    ∃ w : Bag m → ℝ, ∀ A : Fin n → Bag m,
      (∀ j k, j ≠ k → Disjoint (A j) (A k)) →
      ∃ p : Equiv.Perm (Fin n), ∀ i Y, Disjoint (A (p i)) Y →
        Test w (A (p i)) Y → Test (fun X => (v i X : ℝ)) (A (p i)) Y := by
  classical
  obtain ⟨tiny,coh,shared,mx,sep,adj⟩ := splitV
  let f (i : Fin n) (x : Bag m) := if x ∈ U then 2 * l x + 1 else 2 * v i x
  let r : Rows n m := fun i x => (f i x : ℝ)
  have labelled : Labelled r D c := by
    refine ⟨?_,?_,sep,adj⟩
    · intro x hx i j
      by_cases u : x ∈ U
      · simp [r,f,u]
      simp [r,f,u,shared x u hx i j]
    · intro x hx i
      have := mx _ hx i
      exact Nat.cast_le.mpr (by dsimp [f]; split <;> omega)
  have lift (i x y) (dis : Disjoint x y) (h : r i y ≤ r i x) :
      (v i y : ℝ) ≤ v i x := by
    have he : f i y ≤ f i x := Nat.cast_le.mp h
    apply Nat.cast_le.mpr
    by_cases a : x ∈ U
    · have u := tiny x a i
      by_cases b : y ∈ U
      · have t := tiny y b i
        by_cases e : l x = l y
        · exact (coh x a y b dis e i).ge
        simp only [f,if_pos a,if_pos b] at he
        omega
      simp only [f,if_pos a,if_neg b] at he
      omega
    by_cases b : y ∈ U
    · have t := tiny y b i
      simp only [f,if_neg a,if_pos b] at he
      omega
    simp only [f,if_neg a,if_neg b] at he
    omega
  obtain ⟨w,win⟩ := ef1_labelled_maxima r D c labelled
  refine ⟨w,fun A apart => ?_⟩
  obtain ⟨p,hp⟩ := win A apart
  refine ⟨p,fun i Y dis h => ?_⟩
  rcases hp i Y dis h with t|⟨g,hg,t⟩
  · exact .inl (lift i _ _ dis t)
  exact .inr ⟨g,hg,lift i _ _ (dis.mono (erase_subset _ _) (erase_subset _ _)) t⟩
