import AFTD.Prelude

/-!
# coloring_profile_tilt_spend

Topic: information   Node: 8a0a2c0410ad

Provenance: helper lemma. Eliminating total residual activity from the sufficient price test for coloring_profile_shared_budget, toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For a natural t and real r,w,d,B,X,M,L, if X,L are nonnegative and rt+wt(t−1)+dM<B, then dividing those three terms and the additional term LBX by 1+LX gives a sum strictly below B.
-/

theorem coloring_profile_tilt_spend {t : ℕ} {r w d B X M L : ℝ}
    (hL : 0 ≤ L) (hX : 0 ≤ X)
    (h : r*t + w*((t : ℝ)*(t-1 : ℝ)) + d*M < B) :
    r/(1+L*X)*t + w/(1+L*X)*((t : ℝ)*(t-1 : ℝ)) +
        L*B/(1+L*X)*X + d/(1+L*X)*M < B := by
  have h1 : 0 < 1+L*X := by positivity
  field_simp
  linarith only [h]
