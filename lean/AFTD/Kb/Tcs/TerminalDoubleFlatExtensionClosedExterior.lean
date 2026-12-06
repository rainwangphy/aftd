import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalFlagAlternatingTightExtensionsFilterClosedPrefixes
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# terminal_double_flat_extension_closed_exterior

Topic: graphs   Node: f7a52338124a

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

For a nonempty set of labels based in a known unit tree, two alternating sums over flat additions discard every set missing a label based inside its hull, while preserving an arbitrary test of freely selected exterior labels in the surviving case.
-/

open Finset SimpleGraph TerminalHullClosure
namespace ClosedExteriorFlag
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

private theorem remove_flat (H : SimpleGraph V) (ht : H.IsTree) (f : I → V)
    (D : Finset I) (pos : D.Nonempty) (F : Finset I → ℤ) :
    (∑ R∈Dᶜ.powerset, F R *
      (∑ W∈R.powerset, if (tree_metric_hull H ((D∪W).image f)).card=(tree_metric_hull H (D.image f)).card
        then (-1 : ℤ)^W.card else 0))=∑ R∈(close H f D)ᶜ.powerset,F R := by
  classical
  have one (R : Finset I) : (∑ W∈R.powerset,
      if (tree_metric_hull H ((D∪W).image f)).card=(tree_metric_hull H (D.image f)).card
      then (-1 : ℤ)^W.card else 0)=if R⊆(close H f D)ᶜ then 1 else 0 := by
    simp_rw [flat H ht f pos]
    rw [←sum_filter,interval_filter,Finset.sum_powerset_neg_one_pow_card]
    have eq : R∩close H f D=∅ ↔ R⊆(close H f D)ᶜ := by
      constructor
      · intro emp x hx; apply mem_compl.mpr; intro hc
        have in_ := mem_inter.mpr ⟨hx,hc⟩
        rw [emp] at in_
        exact notMem_empty _ in_
      · intro sub; apply eq_empty_iff_forall_notMem.mpr
        intro x hx; exact (mem_compl.mp (sub (mem_inter.mp hx).1)) (mem_inter.mp hx).2
    simp only [eq]
  simp_rw [one,mul_ite,mul_one,mul_zero]
  rw [←sum_filter,interval_filter]
  have inc : (close H f D)ᶜ⊆Dᶜ := by
    intro x hx; exact mem_compl.mpr (fun xd => (mem_compl.mp hx) (contains H f D xd))
  rw [inter_eq_right.mpr inc]

private theorem same (H : SimpleGraph V) (f : I → V) (S B : Finset I)
    (flat_ : (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card) :
    close H f (S∪B)=close H f S := by
  have sub:=tree_metric_hull_mono H (image_subset_image (f:=f) (show S⊆S∪B from subset_union_left))
  have eq:=eq_of_subset_of_card_le sub flat_.le
  simp only [close,eq]
end ClosedExteriorFlag

open Finset SimpleGraph TerminalHullClosure ClosedExteriorFlag in
theorem terminal_double_flat_extension_closed_exterior
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (H : SimpleGraph V) (ht : H.IsTree) (f : I → V) (S : Finset I) (pos : S.Nonempty)
    (F : Finset I → ℤ) :
    (∑ B∈Sᶜ.powerset, if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
     then (-1 : ℤ)^B.card *
       (∑ R∈(S∪B)ᶜ.powerset,F R *
         (∑ W∈R.powerset,if (tree_metric_hull H (((S∪B)∪W).image f)).card=(tree_metric_hull H ((S∪B).image f)).card
           then (-1 : ℤ)^W.card else 0))
     else 0) = if close H f S=S then ∑ R∈Sᶜ.powerset,F R else 0 := by
  classical
  let T := ∑ R∈(close H f S)ᶜ.powerset,F R
  have row (B : Finset I) :
      (if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
       then (-1 : ℤ)^B.card * (∑ R∈(S∪B)ᶜ.powerset,F R *
        (∑ W∈R.powerset,if (tree_metric_hull H (((S∪B)∪W).image f)).card=(tree_metric_hull H ((S∪B).image f)).card
          then (-1 : ℤ)^W.card else 0)) else 0) =
      (if (tree_metric_hull H ((S∪B).image f)).card=(tree_metric_hull H (S.image f)).card
       then (-1 : ℤ)^B.card else 0)*T := by
    split_ifs with h
    · rw [remove_flat H ht f (S∪B) (pos.mono subset_union_left) F,same H f S B h]
    · simp
  simp_rw [row]
  rw [←sum_mul]
  have sel := terminal_hull_flat_extension_mobius_selector H ht f S pos univ (subset_univ _)
  simp only [←Finset.compl_eq_univ_sdiff,univ_inter] at sel
  rw [sel]
  split_ifs with h
  · simp [T,h]
  · simp
