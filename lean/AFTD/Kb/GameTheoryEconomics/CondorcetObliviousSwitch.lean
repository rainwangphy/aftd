import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_oblivious_switch

Topic: social_choice   Node: 36235900a641

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

Let t,h be positive reals with 4t³=1. For real sequences x,y,z on Fin 4 take y,z nondecreasing, x₀≤z₀ and z₃≤x₃. Suppose x+2y+2z takes successive values 5t−h², 5t+28h, 5t+58h+2h², 5t+70h+3h². For reals dx,dy,dz assume y₀−dy≤(t+6h)t³, z₀−dz≤(t−4h)t³, x₁−dx≤(t−4h)t³, y₁−dy≤(t+8h)t³ and x₂−dx≤(t−4h)(t+2h)³. Then (dx+2dy+2dz)/5 exceeds 3t/4+h²/10.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_switch
    (t h : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1) (hh : 0 < h)
    (x y z : Fin 4 → ℝ) (dx dy dz : ℝ)
    (my : Monotone y) (mz : Monotone z)
    (first : x 0 ≤ z 0) (last : z 3 ≤ x 3)
    (a : x 0 + 2*y 0 + 2*z 0 = 5*t-h^2)
    (b : x 1 + 2*y 1 + 2*z 1 = 5*t+28*h)
    (c : x 2 + 2*y 2 + 2*z 2 = 5*t+58*h+2*h^2)
    (d : x 3 + 2*y 3 + 2*z 3 = 5*t+70*h+3*h^2)
    (cy : y 0 ≤ dy+(t+6*h)*t^3)
    (cz : z 0 ≤ dz+(t-4*h)*t^3)
    (cx : x 1 ≤ dx+(t-4*h)*t^3)
    (cy' : y 1 ≤ dy+(t+8*h)*t^3)
    (cx' : x 2 ≤ dx+(t-4*h)*(t+2*h)^3) :
    3*t/4 + h^2/10 < (dx + 2*dy + 2*dz)/5 := by
  have half : 1/2 < t := by
    by_contra! q
    nlinarith only [hc,mul_nonneg (sub_nonneg.mpr q)
      (show 0 ≤ t^2+t/2+1/4 by positivity)]
  have gap : 3/2 < 6*t^2 + 20*h*t + 16*h^2 := by
    nlinarith only [half,mul_pos hh ht,sq_nonneg h]
  have cut : 2*(5*t-h^2)+(5*t+28*h)+2*(5*t+58*h+2*h^2)-2*(5*t+70*h+3*h^2) ≤
      6*z 0+4*y 0+x 1+2*y 1+2*x 2 := by
    linarith only [a,b,c,d,first,last,my (show (2 : Fin 4) ≤ 3 by decide),
      mz (show (2 : Fin 4) ≤ 3 by decide), mz (show (1 : Fin 4) ≤ 3 by decide)]
  linarith only [sq_nonneg h,cut,cy,cz,cx,cy',cx',
    mul_lt_mul_of_pos_right gap (pow_pos hh 2),congrArg (fun w => w*t) hc,congrArg (fun w => w*h) hc]
