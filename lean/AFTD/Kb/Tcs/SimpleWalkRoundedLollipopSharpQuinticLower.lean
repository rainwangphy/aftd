import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkLollipopLeadingLowerBound
import AFTD.Kb.Tcs.LollipopProxyLeadingError
import AFTD.Kb.Tcs.LollipopLeadingPolynomialScaled
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_rounded_lollipop_sharp_quintic_lower

Topic: graphs   Node: eafe8ace8394

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

Rounding the optimizing clique order upward produces a concrete same-order lollipop with index at least cn⁵−n⁴, where c=51/3125+7√21/6250.
-/

open Finset

theorem simple_walk_rounded_lollipop_sharp_quintic_lower (n : ℕ) (hn : 1 ≤ n) :
    let a := (1+Real.sqrt 21)/10
    let c := 51/3125+7*Real.sqrt 21/6250
    ∃ (p : ℕ) (r : Fin p), 1 ≤ p ∧ p ≤ n ∧ |(p : ℝ)-a*n| ≤ 1 ∧
      c*(n : ℝ)^5-(n : ℝ)^4 ≤ (simple_walk_hitting_time_index
        (tree_attach_pendant_path (n-p) (⊤ : SimpleGraph (Fin p)) r) : ℝ) := by
  let a := (1+Real.sqrt 21)/10
  let c : ℝ := 51/3125+7*Real.sqrt 21/6250
  let p := ⌈a*n⌉₊
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)
  have hs' := Real.sqrt_nonneg (21 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; nlinarith only [hs,hs']
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ p := Nat.ceil_pos.mpr (mul_pos ha (by linarith only [hn']))
  have hp1 : p ≤ n := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ (n:ℝ) by positivity)])
  let t := n-p
  have hpt : (n : ℝ)=(p : ℝ)+t := by exact_mod_cast (show n=p+t by dsimp [t]; omega)
  have hceil : a*(n:ℝ) ≤ p := Nat.le_ceil _
  have hfloor : (p : ℝ) < a*(n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hgap : |(p : ℝ)-a*n| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hceil)]; linarith only [hfloor]
  let r : Fin p := ⟨0,by omega⟩
  refine ⟨p,r,hp,hp1,hgap,?_⟩
  have hl := simple_walk_lollipop_leading_lower_bound p t r
  have hR : (p.choose 2 : ℝ)*((p : ℝ)*t*(t+1)+(t : ℝ)*((t : ℝ)^2-1)/3) ≤
      (simple_walk_hitting_time_index (tree_attach_pendant_path t (⊤ : SimpleGraph (Fin p)) r) : ℝ) := by exact_mod_cast hl
  have hErr := (lollipop_proxy_leading_error p t hp).1
  have hscale := (lollipop_leading_polynomial_scaled (n : ℝ) p
    (by linarith only [hn']) (by positivity) (by exact_mod_cast hp1)).2
  try dsimp only at hErr
  try dsimp only at hscale
  rw [← hpt] at hErr
  have ht : (n : ℝ)-(p : ℝ)=t := by linarith only [hpt]
  rw [ht] at hscale
  have hsq : ((p:ℝ)-a*n)^2 ≤ 1 := by
    have hh := sq_le_sq' (abs_le.mp hgap).1 (abs_le.mp hgap).2
    simpa using hh
  have hn3 : (n:ℝ)^3 ≤ (n:ℝ)^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)^3 by positivity) (sub_nonneg.mpr hn')]
  have hh := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n:ℝ)^3 by positivity)
  change c*(n:ℝ)^5-(n:ℝ)^4 ≤ _
  change c*(n:ℝ)^5-_ ≤ (n:ℝ)^3*((p:ℝ)-a*n)^2/2 at hscale
  linarith only [hR,hErr,hscale,hh,hn3]
