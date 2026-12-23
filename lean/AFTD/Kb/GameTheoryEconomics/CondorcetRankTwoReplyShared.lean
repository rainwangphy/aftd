import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankTwoReplyIff

/-!
# condorcet_rank_two_reply_shared

Topic: social_choice   Node: 8a0d6404c33c

Provenance: helper lemma. OP-4157, IN-2651. Step in testing the common-cutoff invariant for condorcet_dimension_le_four. The question concerns repeated uniform replies to four candidates, motivated by the four-seat opposition model in https://hexagonmath.org/pdf/2611.00898v1 and the independent-sampling upper bound in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/two_replies.md.

On n = 2d > 0 ballots in any finite set U suppose the natural-valued ranks M,T are below n there. At every natural cutoff t≤n assume the fractions below t for M, T, and both are at least the fourth, third, and sixth powers of t/n, respectively. There exist replies Y,Z uniform on those n ranks such that Y ≥ M on at least d ballots and Z ≥ max(Y,T) on at least d ballots.
-/

theorem condorcet_rank_two_reply_shared {α : Type} [DecidableEq α]
    (U : Finset α) (n d : ℕ) (hn : U.card=n) (np : 0<n) (half : n=2*d)
    (M T : α → ℕ) (mt : ∀ x ∈ U, M x < n) (tt : ∀ x ∈ U, T x < n)
    (p : RankSlots.Powers U n M T 6) : RankSlots.Two U n d M T := by
  exact (condorcet_rank_two_reply_iff U n d hn np half M T mt tt (RankSlots.relax np p)).mpr
    (RankSlots.overlap np p)
