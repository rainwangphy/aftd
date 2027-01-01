import AFTD.Prelude

/-!
# unit_score_pair_section

Topic: social_choice   Node: e2d0c9662f06

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. Helper in a proposed induction for unit_score_grouped_pairing, which suffices for three ballots by unit_ballots_of_grouped_pairing.

On the half-open interval of indices from l through u minus one, a section chooses two ranks per row in the range from floor(n/3) to n minus one. They and the reserved rank floor((n minus one minus i)/3) sum to n minus one plus d(i). The two chosen ranks have the same aggregate multiplicities as pairing the slots numbered n plus twice i and n plus twice i plus one and dividing each slot number by three, rounding down.
-/

def unit_score_pair_section (n l u : ℕ) (d : ℕ → ℕ) : Prop :=
  ∃ a b : ℕ → ℕ,
    (∀ i, l ≤ i → i < u → n/3 ≤ a i ∧ a i < n ∧ n/3 ≤ b i ∧ b i < n ∧
      (n-1-i)/3 + a i + b i = n-1+d i) ∧
    ∀ j : ℕ, (∑ i ∈ Finset.Ico l u, ((if a i = j then 1 else 0) + (if b i = j then 1 else 0))) =
      ∑ i ∈ Finset.Ico l u, ((if (n+2*i)/3 = j then 1 else 0) + (if (n+2*i+1)/3 = j then 1 else 0))
