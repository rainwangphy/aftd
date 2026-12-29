import AFTD.Prelude

/-!
# subsidy_transfer_unique_low_omission

Topic: fair_division   Node: c73c6fff9815

Provenance: helper lemma. OP-4525, IN-3117. Transfer comparisons, experiment 86575 and state/campaigns/subsidy3117/session3/transfer/NOTES.md.

On a quartet, D(i,j) is a symmetric real score and A(i,j) an ordered real score. For distinct i,j suppose max(A(i,j),A(j,i)) is at least a common threshold μ, and A(i,j) is at most D(i,k) for every third vertex k. Then at most one unordered pair of distinct vertices has D below μ.
-/

theorem subsidy_transfer_unique_low_omission
    (A D : Fin 4 → Fin 4 → ℝ) (μ : ℝ)
    (hs : ∀ i j, D i j = D j i)
    (hmin : ∀ i j, i ≠ j → μ ≤ max (A i j) (A j i))
    (hA : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A i j ≤ D i k) :
    ∀ a b c d, a ≠ b → c ≠ d → D a b < μ → D c d < μ →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have endpoint : ∀ (a b c d : Fin 4), a ≠ b → c ≠ d →
      D a b < μ → D c d < μ → a = c ∨ a = d := by
    intro a b c d hab hcd hu hv
    by_contra! h
    obtain ⟨hac, had⟩ := h
    by_cases hbc : b = c
    · have hdb : d ≠ b := by
        intro h
        apply hcd
        rw [h, hbc]
      have h1 : A a d < μ := lt_of_le_of_lt (hA a d b had hab hdb) hu
      have h2 : A d a < μ := by
        have hdc : D d c < μ := by rwa [hs d c]
        exact lt_of_le_of_lt (hA d a c (Ne.symm had) (Ne.symm hcd) hac) hdc
      have hmax : max (A a d) (A d a) < μ := max_lt h1 h2
      have hge := hmin a d had
      exact not_lt_of_ge hge hmax
    · have h1 : A a c < μ := lt_of_le_of_lt (hA a c b hac hab (Ne.symm hbc)) hu
      have h2 : A c a < μ := lt_of_le_of_lt (hA c a d (Ne.symm hac) hcd had) hv
      have hmax : max (A a c) (A c a) < μ := max_lt h1 h2
      have hge := hmin a c hac
      exact not_lt_of_ge hge hmax
  intro a b c d hab hcd hu hv
  have hu' : D b a < μ := by rwa [hs b a]
  rcases endpoint a b c d hab hcd hu hv with hac | had
  · rcases endpoint b a c d (Ne.symm hab) hcd hu' hv with hbc | hbd
    · exact False.elim (hab (hac.trans hbc.symm))
    · exact Or.inl ⟨hac, hbd⟩
  · rcases endpoint b a c d (Ne.symm hab) hcd hu' hv with hbc | hbd
    · exact Or.inr ⟨had, hbc⟩
    · exact False.elim (hab (had.trans hbd.symm))
