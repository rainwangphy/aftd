import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitScorePairSection

/-!
# unit_score_pair_section_base

Topic: social_choice   Node: 22d8cc9c4962

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. Helper in a proposed induction for unit_score_grouped_pairing, which suffices for three ballots by unit_ballots_of_grouped_pairing.

If u is at most n and d(i) equals i throughout the interval from l up to but excluding u, then a pair section exists there.
-/

theorem unit_score_pair_section_base (n l u : ℕ) (d : ℕ → ℕ) (hu : u ≤ n)
    (hd : ∀ i, l ≤ i → i < u → d i = i) : unit_score_pair_section n l u d := by
  refine ⟨fun i => (n+2*i)/3,fun i => (n+2*i+1)/3,?_,fun _ => rfl⟩
  intro i li iu
  rw [hd i li iu]
  dsimp only
  have r : n-1-i = 3*((n-1-i)/3) ∨ n-1-i = 3*((n-1-i)/3)+1 ∨ n-1-i = 3*((n-1-i)/3)+2 := by omega
  rcases r with h|h|h <;> omega
