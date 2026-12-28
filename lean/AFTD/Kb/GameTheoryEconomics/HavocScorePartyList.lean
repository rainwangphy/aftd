import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HavocScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# havoc_score_party_list

Topic: social_choice   Node: eee955cffbf0

Provenance: helper lemma. arXiv:2612.37812, Proof 4.5, lines 681-688

For a candidate type C with decidable equality and a linear order, an approval profile A represented as a multiset of finite subsets of C, a finite subset P of C, and a candidate c in P such that every ballot B in A containing c equals P, the HAVOC score of c in A equals the rational quotient of the multiplicity of P in A divided by one plus the number of candidates in P strictly less than c.
-/

/-- On a party-list profile, the HAVOC score of a candidate is the D'Hondt quotient. -/
theorem havoc_score_party_list {C : Type*} [DecidableEq C] [LinearOrder C]
    (A : Multiset (Finset C)) (P : Finset C) (c : C) (hc : c ∈ P)
    (hP : ∀ B ∈ A, c ∈ B → B = P) :
    havoc_score A c = (A.count P : ℚ) / ((P.filter (· < c)).card + 1 : ℚ) := by
  induction A using Multiset.induction_on with
  | empty =>
    unfold havoc_score
    simp
  | cons B A ih =>
    have h_cons : ∀ B' ∈ A, c ∈ B' → B' = P := by
      intro B' hB'
      exact hP B' (Multiset.mem_cons_of_mem hB')
    have ih_app := ih h_cons
    unfold havoc_score at ih_app ⊢
    rw [Multiset.map_cons, Multiset.sum_cons]
    by_cases hBP : B = P
    · subst hBP
      simp only [hc, ↓reduceIte]
      rw [Multiset.count_cons_self]
      rw [ih_app]
      push_cast
      ring
    · have hcB : c ∉ B := by
        intro hcB
        exact hBP (hP B (Multiset.mem_cons_self B A) hcB)
      simp only [hcB, ↓reduceIte, zero_add]
      rw [Multiset.count_cons_of_ne (Ne.symm hBP)]
      exact ih_app
