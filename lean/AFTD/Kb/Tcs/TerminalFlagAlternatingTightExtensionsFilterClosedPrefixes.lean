import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling

/-!
# terminal_flag_alternating_tight_extensions_filter_closed_prefixes

Topic: graphs   Node: f9122c03de55

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

Along a nested flag of terminal-label sets, independently inserting optional tight extensions between successive observations and taking alternating sums selects exactly those flags in which every set contains all labels based inside its projected hull.
-/

open Finset SimpleGraph
namespace TerminalHullClosure
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
noncomputable def close (H : SimpleGraph V) (f : I → V) (S : Finset I) : Finset I :=
  univ.filter (fun i => f i∈tree_metric_hull H (S.image f))
theorem contains (H : SimpleGraph V) (f : I → V) (S : Finset I) : S⊆close H f S := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,tree_metric_hull_extensive _ _ (mem_image_of_mem _ hi)⟩

theorem flat (H : SimpleGraph V) (ht : H.IsTree) (f : I → V) {S : Finset I} (pos : S.Nonempty) (B : Finset I) :
    (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card ↔ B⊆close H f S := by
  have sub:=tree_metric_hull_mono H (image_subset_image (f:=f) (show S⊆S∪B from subset_union_left))
  constructor
  · intro sz
    have eq:=eq_of_subset_of_card_le sub sz.le
    intro i hi
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rw [eq]
    exact tree_metric_hull_extensive _ _ (mem_image_of_mem _ (mem_union_right S hi))
  · intro ok
    apply congrArg Finset.card
    apply Subset.antisymm _ sub
    apply tree_metric_hull_le_connected ht (tree_metric_hull_connected ht (pos.image f))
    rintro z hz
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    rcases mem_union.mp hi with h|h
    · exact tree_metric_hull_extensive _ _ (mem_image_of_mem _ h)
    · exact (mem_filter.mp (ok h)).2

theorem interval_filter {I : Type*} [DecidableEq I] (U C : Finset I) :
    U.powerset.filter (fun B => B⊆C)=(U∩C).powerset := by
  ext B; simp only [mem_filter,mem_powerset,subset_inter_iff]

end TerminalHullClosure

open Finset SimpleGraph TerminalHullClosure in
theorem terminal_hull_flat_extension_mobius_selector
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (H : SimpleGraph V) (ht : H.IsTree) (f : I → V) (S : Finset I) (pos : S.Nonempty) (U : Finset I)
    (su : S⊆U) :
    (∑ B∈(U\S).powerset,if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
      then (-1 : ℤ)^B.card else 0) = if U∩close H f S=S then 1 else 0 := by
  classical
  simp_rw [flat H ht f pos]
  rw [←sum_filter,interval_filter,Finset.sum_powerset_neg_one_pow_card]
  have e : (U\S)∩close H f S=∅ ↔ U∩close H f S=S := by
    constructor
    · intro empty
      apply Subset.antisymm _ (subset_inter su (contains H f S))
      intro i hi
      by_contra no
      have mem:=mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hi).1,no⟩,(mem_inter.mp hi).2⟩
      rw [empty] at mem
      exact notMem_empty _ mem
    · intro eq
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hu,hc⟩:=mem_inter.mp hi
      exact (mem_sdiff.mp hu).2 (eq ▸ mem_inter.mpr ⟨(mem_sdiff.mp hu).1,hc⟩)
  simp only [e]

open Finset SimpleGraph TerminalHullClosure
namespace ClosedTerminalFlags
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
def nested (U : Finset I) : List (Finset I) → Prop
  | [] => True
  | S::L => S.Nonempty ∧ S⊆U ∧ nested S L
noncomputable def flagFilter (H : SimpleGraph V) (f : I → V) (U : Finset I) : List (Finset I) → ℤ
  | [] => 1
  | S::L => (∑ B∈(U\S).powerset,if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
      then (-1 : ℤ)^B.card else 0)*flagFilter H f S L

theorem mono (H : SimpleGraph V) (f : I → V) {S T : Finset I} (sub : S⊆T) : close H f S⊆close H f T := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,tree_metric_hull_mono H (image_subset_image sub) (mem_filter.mp hi).2⟩
end ClosedTerminalFlags

open TerminalHullClosure in
open ClosedTerminalFlags Finset SimpleGraph TerminalHullClosure in
theorem terminal_flag_alternating_tight_extensions_filter_closed_prefixes
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (H : SimpleGraph V) (ht : H.IsTree) (f : I → V) (U : Finset I) (L : List (Finset I))
    (uc : close H f U=U) (chain : nested U L) :
    flagFilter H f U L=if ∀ S∈L,close H f S=S then 1 else 0 := by
  classical
  induction L generalizing U with
  | nil => simp [flagFilter]
  | cons S L ih =>
    obtain ⟨pos,sub,nest⟩:=chain
    rw [flagFilter,terminal_hull_flat_extension_mobius_selector H ht f S pos U sub]
    have incl:=ClosedTerminalFlags.mono H f sub
    rw [uc] at incl
    rw [inter_eq_right.mpr incl]
    by_cases eq : close H f S=S
    · rw [if_pos eq,one_mul,ih S eq nest]
      simp [eq]
    · simp [eq]
