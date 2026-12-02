import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMaximalLottery

/-!
# is_maximal_lottery_sum_eq_one

Topic: social_choice   Node: 542b3657ccd1

Provenance: helper lemma. Cai, Gao, Ramakrishnan, Wang, Distortion of Metric Voting with Bounded Randomness, arXiv:2602.08871, Def 2.11

If q is a maximal lottery for a preference profile, then the sum of q(c) over all candidates c equals 1.
-/

/-- The probabilities of a maximal lottery sum to 1. -/
lemma is_maximal_lottery_sum_eq_one {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → C → C → Prop) [∀ v, DecidableRel (pref v)] (q : C → ℝ)
    (hq : is_maximal_lottery pref q) :
    ∑ c : C, q c = 1 := hq.2.1
