import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTransitiveDensity
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet

/-!
# op3412_alternating_transitive_density_one

Topic: combinatorics   Node: 52426a25ad0f

Provenance: formalization of a published result. Source: arXiv:2612.14000 Sec. 9.3, A parity identity for tournaments and the inducibility of carousels

For every natural number n ≥ 1, every tournament T on Fin n, and every 2-colouring c : Fin n → Bool, the alternating transitive density of 1-sets is 1.
-/

/-- For m = 1, the density of alternating transitive sets in any 2-coloured tournament is 1. -/
theorem op3412_alternating_transitive_density_one :
    ∀ (n : ℕ), n ≥ 1 →
      ∀ (T : Digraph (Fin n)) (hT : digraph_is_tournament T) (c : Fin n → Bool),
        alternating_transitive_density T c 1 = 1 := by
  intro n hn T hT c
  classical
  unfold alternating_transitive_density
  have hpred : ∀ X ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)), is_alternating_transitive_set T c 1 X := by
    intro X hX
    rw [Finset.mem_powersetCard] at hX
    obtain ⟨hXsub, hXcard⟩ := hX
    unfold is_alternating_transitive_set
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hXcard
    refine ⟨hXcard, fun _ => x, ?_, ?_, ?_, ?_⟩
    · intro a b h; exact Subsingleton.elim a b
    · rw [hx]; ext y; simp
    · intro i j hij; exact absurd hij (by omega)
    · intro i h; exact absurd h (by omega)
  have hcount : alternating_transitive_count T c 1 = n := by
    unfold alternating_transitive_count
    rw [Finset.filter_true_of_mem hpred]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
  rw [hcount, Fintype.card_fin, Nat.choose_one_right]
  rw [div_self]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
