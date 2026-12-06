import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.CycleTwoGroupSplicePolynomialMargin
import AFTD.Kb.Tcs.CycleTwoGroupSpliceFiniteBox
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSpliceEnvelopeLower
import AFTD.Kb.Tcs.SimpleWalkCycleRootedSplicePositionFormula
import AFTD.Kb.Tcs.CycleTwoGroupSpliceLowerEnvelope

/-!
# cycle_two_group_splice_pays_global_relocation

Topic: graphs   Node: 724b50472305

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

The co-located two-group splice gain strictly pays the entire possible relocation cost for a balanced partition or a dominant singleton. With T=a+b, k=3g+T, c=(g²−1)/(12g), the balanced cost is T²c(k+T²/(2k)). For b>2a take the smaller of that and (k+T)[ab+a(a−1)/2] floor(g²/4)/g.
-/

theorem cycle_two_group_splice_pays_global_relocation (g a b : ℕ) (hg : 3≤g)
    (ha : 1≤a) (hab : a≤b) (r : Fin g) :
    let T : ℚ := (a:ℚ)+b
    let k := 3*(g:ℚ)+T
    let c := ((g:ℚ)^2-1)/(12*g)
    let E := T^2*c*(k+T^2/(2*k))
    let D := (k+T)*((a:ℚ)*b+(a:ℚ)*(a-1)/2)*((g*g/4 : ℕ):ℚ)/g
    (if b≤2*a then E else min E D) <
      simple_walk_rooted_splice_gain (SimpleGraph.cycleGraph g) r a b := by
  have cap_eq : CycleGroupPoly.cap g a b=
      (if b≤2*a then ((a:ℚ)+b)^2*(((g:ℚ)^2-1)/(12*g))*(3*(g:ℚ)+(a+b)+((a:ℚ)+b)^2/(2*(3*(g:ℚ)+(a+b))))
      else min (((a:ℚ)+b)^2*(((g:ℚ)^2-1)/(12*g))*(3*(g:ℚ)+(a+b)+((a:ℚ)+b)^2/(2*(3*(g:ℚ)+(a+b)))))
        ((3*(g:ℚ)+(a+b)+(a+b))*((a:ℚ)*b+(a:ℚ)*(a-1)/2)*((g*g/4:ℕ):ℚ)/g)) := by
    unfold CycleGroupPoly.cap CycleGroupPoly.energy CycleGroupPoly.diameter
    split_ifs <;> first | ring | (congr 1 <;> ring)
  dsimp only;rw [←cap_eq]
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hg
  have he : g=k+3 := by omega
  clear h;subst g
  rcases cycle_two_group_splice_polynomial_margin (k+3) a b hg ha hab with box|hpass
  · rcases cycle_two_group_splice_finite_box (k+3) a b hg ha hab box with hpass|hexact
    · exact hpass.trans_le (simple_walk_cycle_rooted_splice_envelope_lower _ _ _ hg ha hab r)
    · rw [simple_walk_cycle_rooted_splice_position_formula k a b r ha (by omega)];exact hexact
  · exact hpass.trans_le (simple_walk_cycle_rooted_splice_envelope_lower _ _ _ hg ha hab r)
