import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleNonminimalThinObstruction
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUntaggedFanRank
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_untagged_fan_rank_attainment

Topic: combinatorics   Node: 49479d86dd52

Provenance: helper lemma. OP-3554. Sharpness example for the pure-row rank bound, from experiments 101564, 101571 and 101596.

The rank bound five for pure rows with pairwise endpoint separation is attained. On ten labels one can take a 2-weakly compatible split system, a pair A, three tags P disjoint from A with the union of A and each individual tag represented, and a five-element represented side V disjoint from A and P. For every tag t and each pair in V there is a represented side containing A, with tag set {t}, separating the pair. A represented side or its complement belongs to the system.
-/

namespace SplitFiveRank
open SplitSmallTen OP2807.Bridge

def data : List ℕ := [31,223,222,220,216,208,191,190,182,178,176,127,126,110,106,104]
def A := side 768
def P := side 224
def V := side 31

set_option maxHeartbeats 3000000 in
lemma valid : split_sides_two_weakly_compatible (fam data) :=
  works data (by decide +kernel)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
lemma sep : ∀ t ∈ P, ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
    ∃ b ∈ data, A ⊆ (side b)ᶜ ∧ (side b)ᶜ ∩ P = {t} ∧
      (x ∈ (side b)ᶜ ↔ y ∉ (side b)ᶜ) := by decide +kernel
end SplitFiveRank

theorem two_weakly_compatible_untagged_fan_rank_attainment :
    ∃ (S : Finset (Finset (Fin 10))) (A P V : Finset (Fin 10)),
    OP2807.Bridge.Fan S A P ∧ split_sides_two_weakly_compatible S ∧
    A.card = 2 ∧ OP2807.Bridge.Side S V ∧ V ⊆ (A ∪ P)ᶜ ∧ V.card = 5 ∧
    ∀ t ∈ P, ∀ x ∈ V, ∀ y ∈ V, x ≠ y →
      ∃ B, OP2807.Bridge.Side S B ∧ A ⊆ B ∧ B ∩ P = {t} ∧ (x ∈ B ↔ y ∉ B) := by
  open SplitSmallTen SplitFiveRank OP2807.Bridge in
    refine ⟨fam data,A,P,V,?_,valid,by decide +kernel,.inl ?_,by decide +kernel,by decide +kernel,?_⟩
    · unfold Fan Side
      decide +kernel
    · decide +kernel
    intro t ht x hx y hy ne
    obtain ⟨b,m,s,e,w⟩ := sep t ht x hx y hy ne
    have sideB : Side (fam data) (side b) :=
      .inl (Finset.mem_image_of_mem side (List.mem_toFinset.mpr m))
    exact ⟨_,sideB.flip,s,e,w⟩
