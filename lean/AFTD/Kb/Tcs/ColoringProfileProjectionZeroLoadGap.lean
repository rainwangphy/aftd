import AFTD.Prelude

/-!
# coloring_profile_projection_zero_load_gap

Topic: information   Node: d3c1b60a599b

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and ordered blocks. See the recurrence in arXiv:2612.27023 and the bounded-size Theorem 11 in arXiv:2612.29650. New argument recorded in state/campaigns/color3473/PairSuffix.md.

At z=1/100 consider two systems. For offsets 98z,79z,55z,35z and E=147/1000 the terminal loads z,5z give remaining budget (79z+z)((55z+5z)(35z+5z)−4z)−z. For offsets 99z,49z,49z and E'=99z(1/4−z) the load z gives remaining budget (49z+z)²−z. For the first system E+x ≤ (98z+x)((79z+y)((55z+w)(35z+w)−w+y)−y+x) for every real x,y≥0 and w arbitrary. For the second E'+x ≤ (99z+x)((49z+y)²−y+x) for every x≥0 and every real y. Both compressed pairs satisfy ColoringFirstGap.blocked. Their offset product equals the old budget. The initial cap fails and giving half the budget to each of the two classes and a discounted half to their joint family passes all four cuts but makes the corrected value negative.
-/

namespace ColoringFirstGap
noncomputable section

def blocked (z a b E : ℝ) :=
  0 < z ∧ z < 1 ∧ 0 < E ∧ a*b = E ∧ 1-a+z < b ∧
  let t := E/2
  let h := (1-z)*t
  0 < t ∧ 0 < h ∧
    (∀ p q : Bool, (if p then t else 0) + (if q then t else 0) +
      (if p ≠ q then h/(1-z) else 0) ≤ E) ∧
    (a-t)*(b-t)-h < 0

end
end ColoringFirstGap

open ColoringFirstGap in
theorem coloring_profile_projection_zero_load_gap :
    let z : ℝ := 1/100
    let e : ℝ := 147/1000
    let a := 98*z
    let b := 79*z
    let c := 55*z
    let d := 35*z
    let e' := 99*z*(1/4-z)
    blocked z a ((b+z)*((c+5*z)*(d+5*z)-4*z)-z) e ∧
    (∀ x y w : ℝ, 0 ≤ x → 0 ≤ y →
      e + x ≤ (a+x)*((b+y)*((c+w)*(d+w)-w+y)-y+x)) ∧
    blocked z (99*z) ((49*z+z)*(49*z+z)-z) e' ∧
    (∀ x y : ℝ, 0 ≤ x → e' + x ≤ (99*z+x)*((49*z+y)^2-y+x)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [blocked]
  · intro x y w hx hy
    have w0 : (19:ℝ)/100 ≤ (55*(1/100)+w)*(35*(1/100)+w)-w := by
      linarith only [sq_nonneg (w-5/100)]
    have y0 : (15:ℝ)/100 ≤ (79*(1/100)+y)*
        ((55*(1/100)+w)*(35*(1/100)+w)-w+y)-y := by
      linarith only [sq_nonneg (y-1/100),
        mul_le_mul_of_nonneg_left w0 (show 0 ≤ 79*(1/100)+y by positivity)]
    linarith only [hx,sq_nonneg x,
      mul_le_mul_of_nonneg_left y0 (show 0 ≤ 98*(1/100)+x by positivity)]
  · norm_num [blocked]
  · intro x y hx
    have y0 : (1:ℝ)/4-1/100 ≤ (49*(1/100)+y)^2-y := by
      linarith only [sq_nonneg (y-1/100)]
    linarith only [hx,sq_nonneg x,
      mul_le_mul_of_nonneg_left y0 (show 0 ≤ 99*(1/100)+x by positivity)]
