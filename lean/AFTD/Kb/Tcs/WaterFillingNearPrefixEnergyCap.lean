import AFTD.Prelude

/-!
# water_filling_near_prefix_energy_cap

Topic: approximation   Node: 3a65833ae1ed

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

For a normalized prefix whose greedy ratio exceeds 6/5, the combined squared job and LP load energy is bounded by 110 per machine.
-/

open Finset
open scoped BigOperators Pointwise

theorem water_filling_near_prefix_energy_cap {ι : Type*} [Fintype ι] [Nonempty ι]
    (x l : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hxl : ∀ i, x i ≤ l i)
    (Q g : ℝ) (hQ : 0 ≤ Q) (hg : (𝔼 i, l i^2) ≤ g)
    (hn : (6/5:ℝ)*(Q+g) ≤ Q+(𝔼 i, (1+x i)^2)) : Q+g ≤ 110 := by
  have row (i : ι) : (1+x i)^2 ≤ 11+(11/10)*(l i)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr (hxl i)) (show 0 ≤ l i+x i by linarith [hx i,hxl i])
    nlinarith [sq_nonneg (l i-10),hxl i]
  have hh := expect_le_expect (s := univ) (fun i _ => row i)
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at hh
  linarith
