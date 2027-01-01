import AFTD.Prelude

/-!
# school_choice_extends_iterative_clinching

Topic: matching_markets   Node: 5beb53198277

Provenance: formalization of a published result. Source: arXiv:2612.47842 Section 4 (Iterative mutual best, lines 583-590)

For finite types I of students and S of schools with decidable equality, school priorities priority : S → I → I → Prop, and initial quotas q : S → ℕ, a mechanism φ : (I → Option S → Option S → Prop) → I → Option S extends iterative clinching if at every preference profile P, whenever a student-school pair (i, c) belongs to the matched set st.2.2 of a state st : Finset I × (S → ℕ) × Finset (I × Option S) reachable via Relation.ReflTransGen from ⟨Finset.univ, q, ∅⟩ by steps where an unassigned student j ∈ st₁.1 clinches an available option d : Option S (meaning d = none or ∃ s, d = some s ∧ st₁.2.1 s > 0) that is strictly preferred under P j to every other available option x ≠ d, with (st₁.1.filter (fun k => priority s k j)).card < st₁.2.1 s when d = some s, updating to st₂ with j erased from st₁.1, quota of s decremented if d = some s, and (j, d) inserted into st₁.2.2, then φ P i = c.
-/

/-- A mechanism extends iterative clinching if it matches every student-option pair that is iteratively clinched. -/
def school_choice_extends_iterative_clinching
    {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
    (priority : S → I → I → Prop) (q : S → ℕ)
    (φ : (I → Option S → Option S → Prop) → I → Option S) : Prop := open Classical in
  ∀ (P : I → Option S → Option S → Prop) (i : I) (c : Option S),
    (∃ st, Relation.ReflTransGen
      (fun (st₁ st₂ : Finset I × (S → ℕ) × Finset (I × Option S)) =>
        ∃ (j : I) (d : Option S),
          j ∈ st₁.1 ∧
          (d = none ∨ ∃ s, d = some s ∧ st₁.2.1 s > 0) ∧
          (∀ x : Option S, (x = none ∨ ∃ s, x = some s ∧ st₁.2.1 s > 0) → x ≠ d → P j d x) ∧
          (match d with
            | none => True
            | some s => (st₁.1.filter (fun k => priority s k j)).card < st₁.2.1 s) ∧
          st₂ = (st₁.1.erase j,
                 match d with
                 | none => st₁.2.1
                 | some s => Function.update st₁.2.1 s (st₁.2.1 s - 1),
                 insert (j, d) st₁.2.2))
      ⟨Finset.univ, q, ∅⟩ st ∧ (i, c) ∈ st.2.2) →
    φ P i = c
