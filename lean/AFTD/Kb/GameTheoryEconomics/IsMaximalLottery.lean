import AFTD.Prelude

/-!
# is_maximal_lottery

Topic: social_choice   Node: dfb37b0a8783

Provenance: formalization of a published result. Source: Fishburn 1984; Cai, Gao, Ramakrishnan, Wang, Distortion of Metric Voting with Bounded Randomness, arXiv:2602.08871, Def 2.11

A probability distribution q over candidates in an election with voter preference profile pref is a maximal lottery if q is nonnegative, sums to 1, and for every candidate b, the q-average of the voter fraction preferring a drawn candidate a to b minus the fraction preferring b to a is nonnegative.
-/

/-- A probability distribution q over candidates is a maximal lottery if the expected pairwise margin against any candidate is nonnegative. -/
noncomputable def is_maximal_lottery {V C : Type*} [Fintype V] [Fintype C]
    (pref : V → C → C → Prop) [∀ v, DecidableRel (pref v)] (q : C → ℝ) : Prop := (∀ c : C, 0 ≤ q c) ∧
    (∑ c : C, q c = 1) ∧
    (∀ b : C, 0 ≤ ∑ a : C, q a * ((((Finset.univ.filter (fun v => pref v a b)).card : ℝ) / (Fintype.card V : ℝ)) -
      (((Finset.univ.filter (fun v => pref v b a)).card : ℝ) / (Fintype.card V : ℝ))))
