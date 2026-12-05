import AFTD.Prelude

/-!
# lollipop_proxy_leading_error

Topic: graphs   Node: bee458ce550f

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

The finite-order polynomial lower bound differs from its homogeneous degree-five part by at most n⁴/2. Factor the error into two nonnegative terms of that size.
-/

open Finset

theorem lollipop_proxy_leading_error (p t : ℕ) (hp : 1 ≤ p) :
    let n : ℝ := p+t
    let Q := (p.choose 2 : ℝ)*((p : ℝ)*t*(t+1)+(t : ℝ)*((t : ℝ)^2-1)/3)
    let F := (p : ℝ)^2*t^2*(n+2*p)/6
    F-n^4/2 ≤ Q ∧ Q ≤ F+n^4/2 := by
  let P := (p : ℝ)
  let T := (t : ℝ)
  let n := P+T
  let m := P*(P-1)/2
  let e := P*T^2+T^3/3
  let d := P*T-T/3
  have hp' : 1 ≤ P := by dsimp only [P]; exact_mod_cast hp
  have hP : 0 ≤ P := by positivity
  have hT : 0 ≤ T := by positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hmn : 0 ≤ m := by dsimp [m]; exact div_nonneg (mul_nonneg hP (sub_nonneg.mpr hp')) (by norm_num)
  have hdn : 0 ≤ d := by dsimp [d]; nlinarith only [mul_nonneg (sub_nonneg.mpr hp') hT,hT]
  have hen : 0 ≤ e := by dsimp [e]; positivity
  have hm : m ≤ n^2/2 := by dsimp only [m,n]; nlinarith only [mul_nonneg hP hT,sq_nonneg T,hP]
  have hd : d ≤ n^2 := by dsimp only [d,n]; nlinarith only [mul_nonneg hP hT,sq_nonneg T,sq_nonneg P,hT]
  have he : e ≤ n^3 := by
    have h1 : 0 ≤ P^3 := by positivity
    have h2 : 0 ≤ P^2*T := by positivity
    have h3 : 0 ≤ P*T^2 := by positivity
    have h4 : 0 ≤ T^3 := by positivity
    dsimp only [e,n]
    linarith only [h1,h2,h3,h4]
  have hpn : P/2 ≤ n/2 := by dsimp only [n]; linarith only [hT]
  have hu := mul_le_mul hm hd hdn (show 0 ≤ n^2/2 by positivity)
  have hl := mul_le_mul hpn he hen (show 0 ≤ n/2 by positivity)
  have heq : m*(P*T*(T+1)+T*(T^2-1)/3)-P^2*T^2*(n+2*P)/6 = m*d-(P/2)*e := by
    dsimp [m,n,d,e]; ring
  try dsimp only
  push_cast
  rw [Nat.cast_choose_two]
  change P^2*T^2*(n+2*P)/6-n^4/2 ≤ m*(P*T*(T+1)+T*(T^2-1)/3) ∧
    m*(P*T*(T+1)+T*(T^2-1)/3) ≤ P^2*T^2*(n+2*P)/6+n^4/2
  constructor <;> linarith only [heq,hl,hu,mul_nonneg hmn hdn,mul_nonneg (show 0 ≤ P/2 by positivity) hen]
