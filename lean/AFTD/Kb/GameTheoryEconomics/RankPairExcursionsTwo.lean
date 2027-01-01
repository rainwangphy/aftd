import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairExcursionInduction
import AFTD.Kb.GameTheoryEconomics.RankPairShortTransfer

/-!
# rank_pair_excursions_two

Topic: social_choice   Node: d5e42dcf15f3

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. For the binary X-ray problem see https://math.mit.edu/~apost/papers/xray.pdf#page=9 and arXiv:2608.01442 Theorem 1.7 (fractional realization). The criterion allows repeated and unordered sums. The six-row obstruction in arXiv:2608.01442 Example 3.3 has heights 0,3,4,3,4,3,0 and rules out replacing two by three.

Let H be a nonnegative integer path from zero to zero in n steps. For every interval of length at least two whose endpoints are at most h and whose interior is strictly above h, suppose the first or last interior height is at most h+2. Then the list with entry 2i plus the increment of H at zero-based step i is the sum of two permutations of the n consecutive ranks starting at zero.
-/

theorem rank_pair_excursions_two (n : ℕ) (H : ℕ → ℕ)
    (start : H 0 = 0) (finish : H n = 0)
    (short : ∀ l u h : ℕ, l+2 ≤ u → u ≤ n → H l ≤ h → H u ≤ h →
      (∀ k, l < k → k < u → h < H k) → H (l+1) ≤ h+2 ∨ H (u-1) ≤ h+2) :
    ∃ A B : Equiv.Perm (Fin n), ∀ i, (A i).val + (B i).val + H i.val =
      2*i.val + H (i.val+1) := by
  refine rank_pair_excursion_induction n H start finish ?_
  intro l m h bound len left right mid A B p x y hx hy
  refine rank_pair_short_transfer m A B x y (by omega) ?_
  rcases short l (l+m) h (by omega) bound left right mid with a|b
  · have f := p y
    rw [hy,add_zero] at f
    omega
  · have f := p x
    rw [show l+x.val+1 = l+m by omega,show l+x.val = l+m-1 by omega] at f
    omega
