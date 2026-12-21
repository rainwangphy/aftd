import AFTD.Prelude

/-!
# regularized_plurality_score_u

Topic: social_choice   Node: ba17d0dcdfaf

Provenance: original. Related work: arXiv:2610.26535

For m candidates and rational parameter 0 ≤ β < 1, the non-plurality rank score is u = (1 - β) / (1 + (m - 1)β).
-/

/-- The non-plurality position score u as a function of candidates m and parameter β. -/
def regularized_plurality_score_u (m : ℕ) (β : ℚ) : ℚ := (1 - β) / (1 + (m - 1 : ℚ) * β)
