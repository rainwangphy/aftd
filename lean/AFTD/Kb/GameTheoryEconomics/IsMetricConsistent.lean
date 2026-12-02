import AFTD.Prelude

/-!
# is_metric_consistent

Topic: social_choice   Node: ddf6da25e788

Provenance: formalization of a published result. Source: Anshelevich et al. 2018; Cai, Gao, Ramakrishnan, Wang, Distortion of Metric Voting with Bounded Randomness, arXiv:2602.08871, Section 2.2

A metric embedding of voters and candidates into a pseudometric space is consistent with a preference profile if for every voter v and candidates a, b, whenever v strictly prefers a to b, the distance from v to a is at most the distance from v to b.
-/

/-- A metric embedding of voters and candidates is consistent with preferences if voters are closer to preferred candidates. -/
def is_metric_consistent {V C M : Type*} [PseudoMetricSpace M]
    (pref : V → C → C → Prop) (fV : V → M) (fC : C → M) : Prop := ∀ (v : V) (a b : C), pref v a b → dist (fV v) (fC a) ≤ dist (fV v) (fC b)
