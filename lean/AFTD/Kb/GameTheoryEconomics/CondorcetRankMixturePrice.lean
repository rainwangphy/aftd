import AFTD.Prelude

/-!
# condorcet_rank_mixture_price

Topic: social_choice   Node: a4428685824f

Provenance: helper lemma. OP-4157, IN-2587. Conditional maximum law in the adaptive rank approach to https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/rank_transmission.md. The event of interest consists of all bins with spare capacity.

For the maximum of four ranks let S be the set of bins where its mass does not exceed the target mass. Suppose that given a scenario, the first rank has probability A of being in S, the other three each have probability B and all four lie there together with probability at least A times B cubed. The first rank has target marginal. The sum of masses up to the bin capacities is at least .527 minus 1.1532 times an upper bound c on the deficit of the mean product AB below the squared target mass of S. If A and B coincide one may always take c=0. This includes arbitrary mixtures of independent identical inputs, without requiring a unique crossing of the density.
-/

open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 2200

theorem condorcet_rank_mixture_price
    {X I : Type} [Fintype X] [Fintype I] (w : X → ℝ) (u d : I → ℝ)
    (A B : X → ℝ) (c : ℝ)
    (ww : ∀ x, 0 ≤ w x) (wp : (∑ x, w x)=1)
    (full : (∑ i, u i)=1) (pa : ∀ x, 0 ≤ A x) (pb : ∀ x, 0 ≤ B x) :
    let S := Finset.univ.filter (fun i => d i ≤ u i)
    let s := ∑ i ∈ S, u i
    (∑ x, w x * A x)=s →
    (∑ x, w x * A x * B x^3) ≤ ∑ i ∈ S, d i →
    ((A=B ∧ 0 ≤ c) ∨ s^2 ≤ (∑ x, w x*A x*B x) + c) →
    527/1000-(2883/2500)*c ≤ ∑ i, min (d i) (u i) := by
  classical
  intro S s avg inside overlap
  have low : s^2 ≤ (∑ x, w x*A x*B x) + c := by
    rcases overlap with ⟨e,k⟩|f
    · rw [←e]
      have v : 0 ≤ ∑ x, (w x*A x*A x - (2*s)*(w x*A x) + s^2*w x) := by
        refine sum_nonneg fun x _ => ?_
        linarith only [mul_nonneg (ww x) (sq_nonneg (A x-s))]
      rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,avg,wp] at v
      linarith
    exact f
  have tangent (x) : (2883/2500)*(w x*A x*B x) - (29791/62500)*(w x*A x) ≤
      w x*A x*B x^3 := by
    have g := mul_nonneg (mul_nonneg (ww x) (pa x))
      (mul_nonneg (sq_nonneg (B x-31/50)) (show 0 ≤ B x+31/25 by linarith [pb x]))
    linarith only [g]
  have a := sum_le_sum (s:=univ) fun x _ => tangent x
  rw [sum_sub_distrib,←mul_sum,←mul_sum,avg] at a
  have eq : ∑ i, min (d i) (u i) = (∑ i ∈ S, d i) + (1-s) := by
    have k : ∑ i ∈ Sᶜ, u i=1-s := by
      have e := sum_add_sum_compl S u
      unfold s
      linarith only [e,full]
    rw [←k,←sum_add_sum_compl S (fun i => min (d i) (u i))]
    congr 1
    · exact sum_congr rfl fun i hi => min_eq_left (mem_filter.mp hi).2
    refine sum_congr rfl fun i hi => min_eq_right (le_of_not_ge ?_)
    exact fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [eq]
  linarith only [inside,low,a,sq_nonneg ((2883/2500)*s-92291/125000)]
