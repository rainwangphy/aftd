import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalFlagAlternatingTightExtensionsFilterClosedPrefixes
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# terminal_flat_extension_with_one_marked_new_site

Topic: graphs   Node: 8dd2d392c928

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

Between nested label sets in an arbitrary trimmed unit tree, alternate over intermediate additions preserving the projected hull, then mark one label outside the resulting hull. For any integer weight on that label the signed sum vanishes unless the original set contains every upper label based in its hull. In the surviving case the marked sum is exactly the sum outside that hull.
-/

open Finset SimpleGraph TerminalHullClosure
namespace MarkedClosedHull
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
private theorem labels_unchanged (H : SimpleGraph V) (f : I → V) (S B : Finset I)
    (stay : (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card) :
    close H f (S∪B)=close H f S := by
  have sub:=tree_metric_hull_mono H (image_subset_image (f:=f) (show S⊆S∪B from subset_union_left))
  have e:=eq_of_subset_of_card_le sub stay.le
  simp only [close,e]
end MarkedClosedHull

open Finset SimpleGraph TerminalHullClosure MarkedClosedHull in
theorem terminal_flat_extension_with_one_marked_new_site
    {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (H : SimpleGraph V) (ht : H.IsTree) (f : I → V) (S U : Finset I)
    (pos : S.Nonempty) (su : S⊆U) (test : I → ℤ) :
    (∑ B∈(U\S).powerset,if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
      then (-1 : ℤ)^B.card*(∑ j∈(U\(S∪B))\close H f (S∪B),test j) else 0)=
      if U∩close H f S=S then ∑ j∈U\close H f S,test j else 0 := by
  classical
  let R:=∑ j∈U\close H f S,test j
  have row (B : Finset I) :
      (if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
       then (-1 : ℤ)^B.card*(∑ j∈(U\(S∪B))\close H f (S∪B),test j) else 0)=
       (if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
       then (-1 : ℤ)^B.card else 0)*R := by
    split_ifs with st
    · rw [labels_unchanged H f S B st]
      have inside:S∪B⊆close H f S:=union_subset (contains H f S) ((flat H ht f pos B).mp st)
      have equal:(U\(S∪B))\close H f S=U\close H f S := by
        ext j; simp only [mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun mem => h.2 (inside mem)⟩,h.2⟩⟩
      rw [equal]
    · simp
  simp_rw [row]
  rw [←sum_mul,terminal_hull_flat_extension_mobius_selector H ht f S pos U su]
  split_ifs <;> simp [R]
