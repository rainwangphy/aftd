import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringProfileProjectionWindow
import AFTD.Kb.Tcs.ColoringProfileProjectionUnit
import AFTD.Kb.Tcs.ColoringProfileProjectionReversed
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit
import AFTD.Kb.Tcs.ColoringProfileProjectionExpansion

/-!
# coloring_profile_projection_adjacent

Topic: information   Node: 98ef337364b7

Provenance: helper lemma. OP-4256, IN-2886. The affine dual of the sorted chain recurrence introduces one slope between consecutive rows. Here only the last two nonanchor rows need that slope. Experiments 84233 and 84300 with coloring_chain_dual. This is conjectural for arbitrary incidences.

Suppose F is a finite set of rows of sizes from two through |R|, with 2≤|R|≤|S|≤|T|. Let r be a covered-graph independence radius after inserting R,S,T into F. Suppose z>0, |T|z<1, and F has budget E at z. Suppose c≥1 and real A,L satisfy E+jz≤(1−|R|z+jz)(A+c jz) at every natural j≤|R|, and A+c jz≤(1−|S|z+jz)(L+jz) at every natural j≤|S|. If L≤1−|T|z then z≤r.
-/

open ColoringProjection Finset in
theorem coloring_profile_projection_adjacent {n : ℕ} {F : Finset (Finset (Fin n))}
    {R S T : Finset (Fin n)} {z E A c L r : ℝ}
    (hr : IsGraphIndepRadius
      (coloring_profile_covered_graph (insert T (insert S (insert R F)))) r)
    (sizes : ∀ U ∈ F, 2 ≤ U.card ∧ U.card ≤ R.card)
    (rs : 2 ≤ R.card) (ord : R.card ≤ S.card) (top : S.card ≤ T.card)
    (zp : 0 < z) (lim : (T.card:ℝ)*z < 1)
    (bd : Budget z F E) (one : 1 ≤ c)
    (small : ∀ j : ℕ, j ≤ R.card →
      E+(j:ℝ)*z ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z)))
    (large : ∀ j : ℕ, j ≤ S.card →
      A+c*((j:ℝ)*z) ≤ (1-(S.card:ℝ)*z+(j:ℝ)*z)*(L+(j:ℝ)*z))
    (target : L ≤ 1-(T.card:ℝ)*z) : z ≤ r := by
  let s := (R.card:ℝ)*z
  let t := (S.card:ℝ)*z
  let u := (T.card:ℝ)*z
  have sz : 2*z ≤ s := mul_le_mul_of_nonneg_right (by exact_mod_cast rs) zp.le
  have st : s ≤ t := mul_le_mul_of_nonneg_right (by exact_mod_cast ord) zp.le
  have tu : t ≤ u := mul_le_mul_of_nonneg_right (by exact_mod_cast top) zp.le
  have test := ColoringCritical.nat_tests zp (st.trans_lt (tu.trans_lt lim))
    (tu.trans_lt lim) one small large target
  by_contra! lt
  rcases coloring_profile_projection_window hr zp bd lt sz st tu lim test with
    ⟨_,unit,_⟩|⟨_,_,⟨j,gj,sj,tl,th,gap,edge,_⟩,_⟩
  · exact lt.not_ge (coloring_profile_projection_unit hr zp bd (fun U h => (sizes U h).2)
      sz st tu lim unit)
  exact lt.not_ge (coloring_profile_projection_reversed hr zp bd gj sz st tu lim test sj tl th gap edge)
