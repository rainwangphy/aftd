import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDual
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.PPositions
import AFTD.Kb.GameTheoryEconomics.ZeroMemPPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositions

/-!
# subtraction_dual_criterion

Topic: combinatorial_games   Node: d7a1e1cdb216

Provenance: formalization of a published result. Source: arXiv:2612.03458 Lemma 3.4

For any natural number n and subsets S, T : Set (Fin n → ℕ) not containing 0, T equals subtraction_dual S if and only if the union of {0} ∪ T and S ∪ (T + S) is Set.univ and {0} ∪ T is disjoint from S ∪ (T + S).
-/

open Pointwise in
private lemma subtraction_dual_criterion_psp_iff {n : ℕ} (S : Set (Fin n → ℕ))
    (hS : ∀ s ∈ S, s ≠ 0) (x : Fin n → ℕ) :
    subtraction_p_positions S x ↔ x ∈ P_positions S := by
  have key : ∀ k : ℕ, ∀ x : Fin n → ℕ, (∑ i, x i) = k →
      (subtraction_p_positions S x ↔ x ∈ P_positions S) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      rw [subtraction_p_positions.eq_1,
        subtraction_P_positions_eq_iff_compl_mem_P_positions_of_ne_zero hS x]
      constructor
      · rintro h y s hs hxy
        have hlt : (∑ i, y i) < k := by
          have h2 := subtraction_P_positions_eq_iff_compl_sum_lt_sum_add y s (hS s hs)
          rw [← hxy, hx] at h2
          exact h2
        exact fun hy => h s hs (hS s hs) y hxy ((ih (∑ i, y i) hlt y rfl).2 hy)
      · rintro h s hs hsne y hxy
        have hlt : (∑ i, y i) < k := by
          have h2 := subtraction_P_positions_eq_iff_compl_sum_lt_sum_add y s (hS s hs)
          rw [← hxy, hx] at h2
          exact h2
        exact fun hy => h y s hs hxy ((ih (∑ i, y i) hlt y rfl).1 hy)
  exact key (∑ i, x i) x rfl

open Pointwise in
private lemma subtraction_dual_criterion_mem_dual {n : ℕ} (S : Set (Fin n → ℕ))
    (x : Fin n → ℕ) :
    (x ∈ subtraction_dual S) ↔ (subtraction_p_positions S x ∧ x ≠ 0) := by
  unfold subtraction_dual
  rfl

open Pointwise in
private lemma subtraction_dual_criterion_dual_eq {n : ℕ} (S : Set (Fin n → ℕ))
    (hS : 0 ∉ S) : subtraction_dual S = P_positions S \ {0} := by
  have hS' : ∀ s ∈ S, s ≠ 0 := fun s hs => by rintro rfl; exact hS hs
  ext x
  rw [subtraction_dual_criterion_mem_dual, Set.mem_sdiff]
  exact ⟨fun h => ⟨(subtraction_dual_criterion_psp_iff S hS' x).1 h.1, h.2⟩,
    fun h => ⟨(subtraction_dual_criterion_psp_iff S hS' x).2 h.1, h.2⟩⟩

open Pointwise in
private lemma subtraction_dual_criterion_zero_union_dual {n : ℕ} (S : Set (Fin n → ℕ))
    (hS : 0 ∉ S) : ({0} : Set (Fin n → ℕ)) ∪ subtraction_dual S = P_positions S := by
  rw [subtraction_dual_criterion_dual_eq S hS]
  ext x
  rw [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
  constructor
  · rintro (hx0 | ⟨h, _⟩)
    · rw [hx0]; exact zero_mem_P_positions S
    · exact h
  · intro hx
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr ⟨hx, fun hc => h (by simpa using hc)⟩

open Pointwise in
/-- Criterion for the dual subtraction set on Fin n → ℕ (Lemma 3.4). -/
lemma subtraction_dual_criterion {n : ℕ} {S T : Set (Fin n → ℕ)}
    (hS : 0 ∉ S) (hT : 0 ∉ T) :
    T = subtraction_dual S ↔
      ({0} ∪ T) ∪ (S ∪ (T + S)) = Set.univ ∧ Disjoint ({0} ∪ T) (S ∪ (T + S)) := by
  have hS' : ∀ s ∈ S, s ≠ 0 := fun s hs => by rintro rfl; exact hS hs
  have hadd : (({0} : Set (Fin n → ℕ)) ∪ T) + S = S ∪ (T + S) := by
    rw [Set.union_add, Set.singleton_add]
    simp
  constructor
  · intro hTdual
    have hQ : ({0} : Set (Fin n → ℕ)) ∪ T = P_positions S := by
      rw [hTdual, subtraction_dual_criterion_zero_union_dual S hS]
    have hQS : S ∪ (T + S) = P_positions S + S := by
      rw [← hadd, hQ]
    have hcompl := subtraction_P_positions_eq_iff_compl_compl_P_positions_eq_add hS'
    refine ⟨?_, ?_⟩
    · rw [hQ, hQS, ← Set.union_compl_self (P_positions S), hcompl]
    · rw [hQ, hQS, ← hcompl]
      exact disjoint_compl_right
  · rintro ⟨hunion, hdisj⟩
    have hQcompl : (({0} : Set (Fin n → ℕ)) ∪ T)ᶜ = (({0} : Set (Fin n → ℕ)) ∪ T) + S := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ (({0} : Set (Fin n → ℕ)) ∪ T) ∪ (S ∪ (T + S)) := by
          rw [hunion]; exact Set.mem_univ x
        rcases hmem with hmem | hmem
        · exact absurd hmem hx
        · rw [hadd]; exact hmem
      · intro hx
        have hx' : x ∈ S ∪ (T + S) := by
          rw [hadd] at hx; exact hx
        exact fun hQx => (Set.disjoint_left.1 hdisj hQx) hx'
    have hP : P_positions S = ({0} : Set (Fin n → ℕ)) ∪ T :=
      (subtraction_P_positions_eq_iff_compl S hS' _).2 hQcompl
    rw [subtraction_dual_criterion_dual_eq S hS, hP]
    ext x
    rw [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨Or.inr hx, fun hc => hT (hc ▸ hx)⟩
    · rintro ⟨hx | hx, hne⟩
      · exact absurd hx hne
      · exact hx
