import AFTD.Prelude
import AFTD.Kb.Tcs.LuEdgeEightCycleNormalizedWordCount
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuEdgeTenCycleCount
import AFTD.Kb.Tcs.G

/-!
# lu_edge_eight_cycle_count_dimension_three

Topic: graphs   Node: c6f4f8449797

Provenance: helper lemma. OP-3535, Problem 1 of https://doi.org/10.3390/axioms15080626. Internal lemma for lu_edge_eight_cycle_count_dimension_three_prime_field.

For any finite field of order q, in either orientation, each edge in dimension three starts exactly (q−1)²((q−2)²+1) simple eight-cycles. This also holds in characteristic two.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace LUOct
open SimpleGraph SimpleGraph.Walk

theorem path_eq {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    simple_graph_cycles_starting_with_edge G x y 8 =
      Nat.card {w : G.Walk y x // w.IsPath ∧ w.length = 7} := by
  let f : {w : G.Walk y x // w.IsPath ∧ w.length = 7} →
      {w : G.Walk x x // w.IsCycle ∧ w.length = 8 ∧ w.snd = y} :=
    fun w => ⟨.cons h w.val,by
      simp only [isCycle_iff_isPath_tail_and_le_length, getVert_cons_succ, tail_cons, isPath_copy, length_cons,
        w.property.2]
      exact ⟨⟨w.property.1,by decide⟩,True.intro,by simp⟩⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v eq
    have e : Walk.cons h u.val = Walk.cons h v.val := congrArg Subtype.val eq
    cases u with
    | mk u hu =>
      cases v with
      | mk v hv =>
        injection e
        apply Subtype.ext
        assumption
  · rintro ⟨w,hc,hl,hs⟩
    cases w with
    | nil => simp at hl
    | @cons _ z _ g p =>
      rw [snd_cons] at hs
      subst z
      rw [length_cons] at hl
      have hpath := hc.isPath_tail
      simp only [getVert_cons_succ,tail_cons,isPath_copy] at hpath
      exact ⟨⟨p,hpath,by omega⟩,rfl⟩

theorem swap_eq {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    simple_graph_cycles_starting_with_edge G x y 8 =
      simple_graph_cycles_starting_with_edge G y x 8 := by
  rw [path_eq h,path_eq h.symm]
  exact Nat.card_congr {
    toFun := fun w => ⟨w.val.reverse, (isPath_reverse_iff _).mpr w.property.1, by simp [w.property.2]⟩
    invFun := fun w => ⟨w.val.reverse, (isPath_reverse_iff _).mpr w.property.1, by simp [w.property.2]⟩
    left_inv := by intro w; simp
    right_inv := by intro w; simp }

end LUOct

namespace LUOct
open LUEdge
variable {F : Type} [Field F]

theorem orthogonal {s t u v w : F}
    (h : valid (s,t,u,v,w)) :
    (1-s)*(1-t)*u = -(s*t) ∧ (s-1)*(s-t)*v = -t ∧ (t-1)*(t-s)*w = -s := by
  obtain ⟨_,_,_,_,_,_,h0,h1,h2⟩ := h
  refine ⟨?_,?_,?_⟩
  · linear_combination h2 - (s+t)*h1 + s*t*h0
  · linear_combination h2 - (1+t)*h1 + t*h0
  · linear_combination h2 - (1+s)*h1 + s*h0

theorem alternating {s t u v w : F}
    (h : valid (s,t,u,v,w)) (hs : s = 0) : t = 1 ∧ v = -1 ∧ w = -u := by
  subst s
  obtain ⟨e,_,_⟩ := orthogonal h
  obtain ⟨_,_,_,hu,_,_,h0,h1,_⟩ := h
  have et : t = 1 := by
    simp [hu] at e
    exact (sub_eq_zero.mp e).symm
  subst t
  exact ⟨rfl,by linear_combination h0-h1,by linear_combination h1⟩

def uniqueForm (s t : F) : Shape F :=
  (s,t,-(s*t)/((1-s)*(1-t)), -t/((s-1)*(s-t)), -s/((t-1)*(t-s)))

def slopes (z : F × F) : Prop :=
  ((z.1 ≠ 0 ∧ z.1 ≠ 1) ∧ (z.2 ≠ 0 ∧ z.2 ≠ 1)) ∧ z.1 ≠ z.2

theorem classified {s t u v w : F}
    (h : valid (s,t,u,v,w)) (hs : s ≠ 0) :
    slopes (s,t) ∧ uniqueForm s t = (s,t,u,v,w) := by
  obtain ⟨ea,eb,ec⟩ := orthogonal h
  obtain ⟨h1,hts,ht,_,_,_,_⟩ := h
  have h2 : t ≠ 1 := by
    rintro rfl
    simp [hs] at ec
  refine ⟨⟨⟨⟨hs,h1⟩,ht,h2⟩,hts.symm⟩,?_⟩
  simp only [uniqueForm, Prod.mk.injEq, true_and]
  rw [div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h1.symm) (sub_ne_zero.mpr h2.symm)),
    div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr hts.symm)),
    div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h2) (sub_ne_zero.mpr hts))]
  exact ⟨by linear_combination -ea,by linear_combination -eb,by linear_combination -ec⟩

theorem build {s t : F} (h : slopes (s,t)) : valid (uniqueForm s t) := by
  change ((s ≠ 0 ∧ s ≠ 1) ∧ t ≠ 0 ∧ t ≠ 1) ∧ s ≠ t at h
  obtain ⟨⟨⟨hs,h1⟩,ht,h2⟩,hst⟩ := h
  have d1 := sub_ne_zero.mpr h1.symm
  have d2 := sub_ne_zero.mpr h2.symm
  have ds := sub_ne_zero.mpr h1
  have dt := sub_ne_zero.mpr h2
  have dst := sub_ne_zero.mpr hst
  have dts := sub_ne_zero.mpr hst.symm
  refine ⟨h1,hst.symm,ht,
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hs ht)) (mul_ne_zero d1 d2),
    div_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero ds dst),
    div_ne_zero (neg_ne_zero.mpr hs) (mul_ne_zero dt dts),?_,?_,?_⟩
  all_goals
    rw [show 1-s = -(s-1) by ring, show 1-t = -(t-1) by ring, show t-s = -(s-t) by ring]
    field_simp
    ring
end LUOct

namespace LUOct
open LUEdge
variable {F : Type} [Field F] [Finite F]

theorem split_shapes :
    Nat.card {z : Shape F // valid z} =
    (Nat.card F - 1) + Nat.card {z : F × F // slopes z} := by
  rw [split_card valid (fun z : Shape F => z.1 = 0)]
  congr 1
  · rw [← avoid_one (F:=F)]
    refine pred_card (fun u : F => (0,1,u,-1,-u)) (fun z : Shape F => z.2.2.1)
      ?_ ?_ ?_ ?_
    · intro u hu
      simp [valid,hu]
    · rintro ⟨s,t,u,v,w⟩ ⟨h,_⟩
      exact h.2.2.2.1
    · intro u _; rfl
    · rintro ⟨s,t,u,v,w⟩ ⟨h,hs⟩
      obtain ⟨ht,hv,hw⟩ := alternating h hs
      change s = 0 at hs
      subst s t v w
      rfl
  · refine pred_card (fun z : F × F => uniqueForm z.1 z.2) (fun z : Shape F => (z.1,z.2.1))
      ?_ ?_ ?_ ?_
    · rintro ⟨s,t⟩ h
      exact ⟨build h,h.1.1.1⟩
    · rintro ⟨s,t,u,v,w⟩ ⟨h,hs⟩
      exact (classified h hs).1
    · intro z _; rfl
    · rintro ⟨s,t,u,v,w⟩ ⟨h,hs⟩
      exact (classified h hs).2

theorem count_shapes (hF : 2 ≤ Nat.card F) :
    Nat.card {z : Shape F // valid z} = (Nat.card F - 2)^2 + 1 := by
  let P (s : F) := s ≠ 0 ∧ s ≠ 1
  have diagonal : Nat.card {z : F × F // (P z.1 ∧ P z.2) ∧ z.1 = z.2} = Nat.card F - 2 := by
    rw [← avoid_two (1:F) one_ne_zero]
    refine pred_card (fun s => (s,s)) Prod.fst (fun _ h => ⟨⟨h,h⟩,rfl⟩)
      (fun _ h => h.1.1) (fun _ _ => rfl) ?_
    rintro ⟨s,t⟩ ⟨_,h⟩
    exact Prod.ext rfl h
  have hh := split_card (fun z : F × F => P z.1 ∧ P z.2) (fun z => z.1 = z.2)
  rw [card_sep P P,diagonal,show Nat.card {x // P x} = Nat.card F - 2 from
    avoid_two (1:F) one_ne_zero,← sq] at hh
  change (Nat.card F - 2)^2 = Nat.card F - 2 + Nat.card {z : F × F // slopes z} at hh
  rw [split_shapes,hh]
  omega
end LUOct

theorem lu_edge_eight_cycle_count_dimension_three {F : Type} [Field F] [Finite F]
    {x y : LUWalk.V F 3} (h : (lazebnik_ustimenko_lambda_graph F 3).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F 3) x y 8 =
      (Nat.card F - 1)^2 * ((Nat.card F - 2)^2 + 1) := by
  have q : 2 ≤ Nat.card F := by
    letI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have red {z z' : LUWalk.V F 3} (a : (lazebnik_ustimenko_lambda_graph F 3).Adj z z')
      (hz : z.isLeft = true) :
      simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F 3) z z' 8 =
        (Nat.card F - 1)^2 * Nat.card {v : LUOct.Shape F // LUOct.valid v} :=
    lu_edge_eight_cycle_normalized_word_count a hz
  by_cases hx : x.isLeft = true
  · rw [red h hx,LUOct.count_shapes q]
  · have hy : y.isLeft = true := by
      rw [LUWalk.flip h] at hx
      cases hs : y.isLeft <;> simp_all
    rw [LUOct.swap_eq h,red h.symm hy,LUOct.count_shapes q]
