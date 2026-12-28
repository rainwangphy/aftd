import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileThreeAffineValue
import AFTD.Kb.Tcs.ColoringProfileReverseStep
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRadiusValues
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_reverse

Topic: information   Node: dce7591e259b

Provenance: original. Related work: OP-4256, IN-3087. Prescribed unequal channel sizes, toward coloring_profile_nested_shared_optimum. Growth formula from arXiv:2612.27023 Theorem IV.13, bounded-size regime in arXiv:2612.29650 Theorem 11. Reuse the row deletion at a first zero from OP-3937 and the three-row integer exchange from OP-4256. Use the affine three-row lower bound to start the reverse insertion estimate at q=r/z if the radius r is smaller than z. Positivity contradicts the vanishing on the covered letters. The incidence restrictions enter only through the quadratic step.

For a natural n let R,S,T be finite subsets of Fin n with |R|≤|S|≤|T|. Take real numbers z>0 with |T|z<1, E≥0, c≥1, A and L with L≤1−|T|z. Assume E+jz≤(1−|R|z+jz)(A+c jz) for every natural j≤|R| and A+c jz≤(1−|S|z+jz)(L+jz) for every natural j≤|S|. Suppose also 2≤|R|. Use ReverseColor.Peels at z. From (F,L) one may pass to (insert V F,B) as follows. Put U equal to the union of F, I=V∩U, p=z|V∖U| and m=z|I|. For x in I let N(x) be the union of the rows of F containing x. Set dₓ=|(U∖V)∖N(x)|, D=Σ over x in I of dₓ/(1+zdₓ), and M=½Σ over x in I of |I∖N(x)|. Require p<1 and B≤(1−qp)L−qpm+q z²(qpD−(1−qp)M) for all real 0<q≤1. Peels z G B H A means (G,B) is obtained from (H,A) by zero or more such steps. For every G of type Finset (Finset (Fin n)) assume ReverseColor.Peels z G 0 (insert T (insert S {R})) E. For every real r with IsGraphIndepRadius (coloring_profile_covered_graph G) r one has z≤r.
-/

open Finset ColoringProjection ReverseColor in
theorem coloring_profile_projection_reverse {n : ℕ} {G : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E A c L r : ℝ}
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph G) r)
    (peel : Peels z G 0 (insert T (insert S {R})) E)
    (rs : 2 ≤ R.card) (ord : R.card ≤ S.card) (top : S.card ≤ T.card)
    (zp : 0 < z) (lim : (T.card:ℝ)*z < 1) (en : 0 ≤ E) (one : 1 ≤ c)
    (small : ∀ j : ℕ, j ≤ R.card →
      E+(j:ℝ)*z ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)))
    (large : ∀ j : ℕ, j ≤ S.card →
      A+c*((j:ℝ)*z) ≤ (1-(S.card:ℝ)*z+(j:ℝ)*z)*(L+(j:ℝ)*z))
    (target : L ≤ 1-(T.card:ℝ)*z) : z ≤ r := by
  by_contra! lt
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have qb : q < 1 := (div_lt_one zp).mpr lt
  have eq : q*z = r := div_mul_cancel₀ _ zp.ne'
  have a : (1:ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
  have zl := (le_mul_of_one_le_left zp.le a).trans_lt lim
  obtain ⟨W,em,zero,nn,recW,_⟩ := coloring_profile_radius_values G hr
  have rw₀ : Rec G r W := ⟨em,recW⟩
  have gone := usedZero rw₀ (lt.trans zl) zero
  rw [← eq] at rw₀
  have pos := coloring_profile_reverse_step peel qp qb.le zp rw₀ nn (by
    intro W₀ r₀
    have u : useSet (insert T (insert S {R})) = R ∪ S ∪ T := by
      simp [useSet,union_comm,union_left_comm]
    rw [u]
    exact coloring_profile_three_affine_value ord top zp lim en one small large target qp qb r₀)
  rw [gone,mul_zero] at pos
  exact lt_irrefl _ pos
