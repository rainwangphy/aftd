import AFTD.Prelude
import AFTD.Kb.Tcs.PatternRaceProb
import AFTD.Kb.Tcs.AutocorrelationProfile

/-!
# has_cyclic_profile_race

Topic: combinatorics   Node: b5a917691b2a

Provenance: formalization of a published result. Source: scout/2612-33153-which-coins-admit-cyclic-races.md:113

A predicate asserting that m is at least 3 (3 ≤ m) and there exists a cyclic race of m distinct autocorrelation profiles at common word length n: there exists a coin bias p strictly between 0 and 1 and an m-tuple of binary words of length n whose autocorrelation profiles are pairwise distinct, such that each word i beats word (i + 1) mod m with winning probability strictly greater than 1/2 in independent coin-tossing races under pattern_race_prob.
-/

/-- Existence of a cyclic race of m distinct autocorrelation profiles at common word length n. -/
def has_cyclic_profile_race (m : ℕ) (n : ℕ) : Prop :=
  ∃ hm : 3 ≤ m,
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ∃ w : Fin m → List Bool,
        (∀ i : Fin m, (w i).length = n) ∧
        (∀ i j : Fin m, i ≠ j → autocorrelation_profile (w i) ≠ autocorrelation_profile (w j)) ∧
        (∀ i : Fin m, 1 / 2 < pattern_race_prob p (w i) (w ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
