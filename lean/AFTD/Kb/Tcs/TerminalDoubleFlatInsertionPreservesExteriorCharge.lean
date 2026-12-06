import AFTD.Prelude
import AFTD.Kb.Tcs.TerminalDoubleFlatExtensionClosedExterior
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.TerminalFlagAlternatingTightExtensionsFilterClosedPrefixes

/-!
# terminal_double_flat_insertion_preserves_exterior_charge

Topic: graphs   Node: 6af6ddd31b2d

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

For labels based in a trimmed unit tree with arbitrary tip and hub masses, a double signed insertion selects an absolutely closed starting set and preserves every exterior subset test based on its cardinality and on the change in both projected-plus-terminal vertex count and mass. The projected-plus-terminal convention gives the actual observation at cardinalities at least two.
-/

open Finset SimpleGraph TerminalHullClosure
namespace ProjectedHullCharge
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
noncomputable def footprint (H : SimpleGraph V) (f : I → V) (S : Finset I) := tree_metric_hull H (S.image f)
noncomputable def data (H : SimpleGraph V) (f : I → V) (tips : I → ℕ) (hubs : V → ℕ) (S : Finset I) : ℕ × ℕ :=
  (S.card+(footprint H f S).card,(∑ i∈S,tips i)+∑ y∈footprint H f S,hubs y)
private theorem unchanged (H : SimpleGraph V) (f : I → V) (S B : Finset I)
    (h : (footprint H f (S∪B)).card=(footprint H f S).card) :
    footprint H f (S∪B)=footprint H f S :=
  (eq_of_subset_of_card_le (tree_metric_hull_mono H (image_subset_image (f:=f)
    (show S⊆S∪B from subset_union_left))) h.le).symm

private theorem increment (H : SimpleGraph V) (ht : H.IsTree) (f : I → V) (tips : I → ℕ) (hubs : V → ℕ)
    (S B R : Finset I) (pos : S.Nonempty) (fl : (footprint H f (S∪B)).card=(footprint H f S).card)
    (ext_ : Disjoint (S∪B) R) :
    data H f tips hubs ((S∪B)∪R) - data H f tips hubs (S∪B) =
    data H f tips hubs (S∪R)-data H f tips hubs S := by
  have f0:=unchanged H f S B fl
  have br:= (flat H ht f pos B).mp fl
  have big : B⊆close H f (S∪R) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,tree_metric_hull_mono H (image_subset_image (f:=f)
      (show S⊆S∪R from subset_union_left)) (mem_filter.mp (br hi)).2⟩
  have f1:=unchanged H f (S∪R) B ((flat H ht f (pos.mono subset_union_left) B).mpr big)
  rw [union_right_comm S R B] at f1
  have sr : Disjoint S R := Disjoint.mono_left subset_union_left ext_
  apply Prod.ext
  · change ((S∪B)∪R).card+(footprint H f ((S∪B)∪R)).card-((S∪B).card+(footprint H f (S∪B)).card)=(S∪R).card+(footprint H f (S∪R)).card-(S.card+(footprint H f S).card)
    simp only [data,card_union_of_disjoint ext_,card_union_of_disjoint sr,f0,f1]
    omega
  · change ((∑ i∈(S∪B)∪R,tips i)+∑ y∈footprint H f ((S∪B)∪R),hubs y)-
          ((∑ i∈S∪B,tips i)+∑ y∈footprint H f (S∪B),hubs y)=((∑ i∈S∪R,tips i)+∑ y∈footprint H f (S∪R),hubs y)-((∑ i∈S,tips i)+∑ y∈footprint H f S,hubs y)
    simp only [data,sum_union ext_,sum_union sr,f0,f1]
    omega
end ProjectedHullCharge

open Finset SimpleGraph TerminalHullClosure ProjectedHullCharge in
theorem terminal_double_flat_insertion_preserves_exterior_charge
    {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (H : SimpleGraph V) (ht : H.IsTree) (f : I → V) (tips : I → ℕ) (hubs : V → ℕ)
    (S : Finset I) (pos : S.Nonempty) (F : ℕ → ℕ × ℕ → ℤ) :
    let O:=data H f tips hubs
    (∑ B∈Sᶜ.powerset, if (footprint H f (S∪B)).card=(footprint H f S).card then (-1 : ℤ)^B.card *
      (∑ R∈(S∪B)ᶜ.powerset,F R.card (O ((S∪B)∪R)-O (S∪B)) *
        (∑ W∈R.powerset, if (footprint H f ((S∪B)∪W)).card=(footprint H f (S∪B)).card
           then (-1 : ℤ)^W.card else 0)) else 0) =
      if close H f S=S then ∑ R∈Sᶜ.powerset,F R.card (O (S∪R)-O S) else 0 := by
  dsimp only
  rw [←terminal_double_flat_extension_closed_exterior H ht f S pos
    (fun R => F R.card (data H f tips hubs (S∪R)-data H f tips hubs S))]
  apply sum_congr rfl; intro B _
  change (if (footprint H f (S∪B)).card=(footprint H f S).card then _ else _) =
         (if (footprint H f (S∪B)).card=(footprint H f S).card then _ else _)
  split_ifs with h
  · congr 1
    apply sum_congr rfl
    intro R hR
    have dis : Disjoint (S∪B) R := disjoint_left.mpr (fun x hx hr => (mem_compl.mp (mem_powerset.mp hR hr)) hx)
    rw [increment H ht f tips hubs S B R pos h dis]
    rfl
  · rfl
