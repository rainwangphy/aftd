import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# lollipop_leading_polynomial_scaled

Topic: graphs   Node: 075a17ff95b2

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

The homogeneous quintic p²(n−p)²(n+2p)/6 is maximized at p=(1+√21)n/10, with an explicit quadratic deficit above and below. Factor the polynomial and bound its cubic quotient in the Bernstein basis.
-/

open Finset

private theorem lollipop_leading_polynomial_stability (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let a := (1+Real.sqrt 21)/10
    let c := 51/3125+7*Real.sqrt 21/6250
    let f := x^2*(1-x)^2*(1+2*x)/6
    (x-a)^2/20 ≤ c-f ∧ c-f ≤ (x-a)^2/2 := by
  let a : ℝ := (1+Real.sqrt 21)/10
  let c : ℝ := 51/3125+7*Real.sqrt 21/6250
  have hs := Real.sq_sqrt (show (0 : ℝ)≤21 by norm_num)
  have hs' := Real.sqrt_nonneg (21 : ℝ)
  have hlo : (1:ℝ)/2 ≤ a := by dsimp [a]; nlinarith only [hs,hs']
  have hhi : a ≤ 1 := by dsimp [a]; nlinarith only [hs,hs']
  have hroot : 5*a^2-a-1=0 := by dsimp [a]; nlinarith only [hs]
  have hC : c=7*a/625+19/1250 := by dsimp [c,a]; ring
  let w₀ := (1-x)^3
  let w₁ := 3*x*(1-x)^2
  let w₂ := 3*x^2*(1-x)
  let w₃ := x^3
  have hx' := sub_nonneg.mpr hx1
  have hw₀ : 0≤w₀ := by dsimp [w₀]; positivity
  have hw₁ : 0≤w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0≤w₂ := by dsimp [w₂]; positivity
  have hw₃ : 0≤w₃ := by dsimp [w₃]; positivity
  have hsum : w₀+w₁+w₂+w₃=1 := by dsimp [w₀,w₁,w₂,w₃]; ring
  let b₀ := 3*(4-a)/25
  let b₁ := (37*a+2)/25
  let b₂ := (131*a+51)/75
  let b₃ := (17*a+7)/25
  let q := b₀*w₀+b₁*w₁+b₂*w₂+b₃*w₃
  have hlow : (3:ℝ)/10 ≤ q := by
    have h₀ := mul_le_mul_of_nonneg_right (show (3:ℝ)/10 ≤ b₀ by dsimp [b₀]; linarith only [hhi]) hw₀
    have h₁ := mul_le_mul_of_nonneg_right (show (3:ℝ)/10 ≤ b₁ by dsimp [b₁]; linarith only [hlo]) hw₁
    have h₂ := mul_le_mul_of_nonneg_right (show (3:ℝ)/10 ≤ b₂ by dsimp [b₂]; linarith only [hlo]) hw₂
    have h₃ := mul_le_mul_of_nonneg_right (show (3:ℝ)/10 ≤ b₃ by dsimp [b₃]; linarith only [hlo]) hw₃
    dsimp only [q]; linarith only [h₀,h₁,h₂,h₃,hsum]
  have hupp : q ≤ 3 := by
    have h₀ := mul_le_mul_of_nonneg_right (show b₀ ≤ 3 by dsimp [b₀]; linarith only [hlo]) hw₀
    have h₁ := mul_le_mul_of_nonneg_right (show b₁ ≤ 3 by dsimp [b₁]; linarith only [hhi]) hw₁
    have h₂ := mul_le_mul_of_nonneg_right (show b₂ ≤ 3 by dsimp [b₂]; linarith only [hhi]) hw₂
    have h₃ := mul_le_mul_of_nonneg_right (show b₃ ≤ 3 by dsimp [b₃]; linarith only [hhi]) hw₃
    dsimp only [q]; linarith only [h₀,h₁,h₂,h₃,hsum]
  have hid : 6*(c-x^2*(1-x)^2*(1+2*x)/6)=(x-a)^2*q := by
    rw [hC]; dsimp only [q,b₀,b₁,b₂,b₃,w₀,w₁,w₂,w₃]
    linear_combination ((500*a*x^2-600*a*x+15*a-750*x^3+925*x^2-57)/625)*hroot
  change (x-a)^2/20 ≤ c-_ ∧ c-_ ≤ (x-a)^2/2
  constructor
  · linarith only [hid,mul_le_mul_of_nonneg_left hlow (sq_nonneg (x-a))]
  · linarith only [hid,mul_le_mul_of_nonneg_left hupp (sq_nonneg (x-a))]

theorem lollipop_leading_polynomial_scaled (n p : ℝ) (hn : 0<n) (hp : 0≤p) (hpn : p≤n) :
    let a := (1+Real.sqrt 21)/10
    let c := 51/3125+7*Real.sqrt 21/6250
    let F := p^2*(n-p)^2*(n+2*p)/6
    n^3*(p-a*n)^2/20 ≤ c*n^5-F ∧ c*n^5-F ≤ n^3*(p-a*n)^2/2 := by
  let a : ℝ := (1+Real.sqrt 21)/10
  let c : ℝ := 51/3125+7*Real.sqrt 21/6250
  have h := lollipop_leading_polynomial_stability (p/n) (div_nonneg hp hn.le) ((div_le_one hn).mpr hpn)
  dsimp only at h ⊢
  have lo := mul_le_mul_of_nonneg_right h.1 (show 0≤n^5 by positivity)
  have hi := mul_le_mul_of_nonneg_right h.2 (show 0≤n^5 by positivity)
  have hF : (p/n)^2*(1-p/n)^2*(1+2*(p/n))/6*n^5 = p^2*(n-p)^2*(n+2*p)/6 := by
    field_simp <;> ring
  have hR : (p/n-a)^2*n^5 = n^3*(p-a*n)^2 := by field_simp <;> ring
  change (p/n-a)^2/20*n^5 ≤ (c-_)*n^5 at lo
  change (c-_)*n^5 ≤ (p/n-a)^2/2*n^5 at hi
  change n^3*(p-a*n)^2/20 ≤ c*n^5-_ ∧ c*n^5-_ ≤ n^3*(p-a*n)^2/2
  rw [sub_mul,hF] at lo hi
  constructor <;> linarith only [hR,lo,hi]
