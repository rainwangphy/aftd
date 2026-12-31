import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ReverseOfferConflict
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation

/-!
# reefx_no_prescribed_mms_fraction

Topic: fair_division   Node: f8b0c423bb25

Provenance: original. Related work: OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Experiments 95886, 95888, 95890, 95893 and 95917. Compare eefx_with_unenvied_target for a single protected owner.

For every real α greater than zero, there exists a valuation profile v on three agents and seven goods such that all of the following hold. For every i the valuation v i is monotone and has value zero on the empty set. The maximin share of agent zero among three agents is strictly positive. A complete allocation exists that is EFX for each distinct observer and target and every deletion, including zero marginal goods. For every complete allocation σ with is_reefx_allocation v σ, agent zero's utility v 0 (bundle_of σ 0) is strictly less than α times maximin_share (v 0) 3.
-/

namespace ReverseShare
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Finset
abbrev Goods := Finset (Fin 7)
abbrev Allocation := Fin 7 → Fin 3
abbrev Offer := Goods × ℕ

def offers (i : Fin 3) : Finset Offer := insert (∅,0)
  ((![{({0,1},2),({2,3},3),({2,4},1),({3,5},1),({3,6},3),({5,6},1),({4,5,6},2)},
     {({3},1),({2,4},3),({1,5},5),({3,5},3),({2,6},2),({4,6},4)},
     {({1,2},5),({3},1),({1,3},5),({1,4},5),({3,4},3),({2,5},4),({4,5},2),({1,6},5),({2,6},2)}] : Fin 3 → Finset Offer) i)

abbrev rank := ReverseOffer.rank offers
noncomputable abbrev val := ReverseOffer.val offers
open ReverseOffer

lemma zeros : ∀ i, (∅,0) ∈ offers i := fun _ => mem_insert_self _ _
def witness : Allocation := ![0,1,0,2,0,1,2]
def division : Allocation := ![0,0,1,1,2,2,2]

lemma valued {c : ℝ} (hc : 0 ≤ c) (i : Fin 3) :
    is_monotone_valuation (val c i) ∧ val c i ∅ = 0 := by
  have z : ∀ j, rank j ∅ = 0 := by decide +kernel
  have e : val c i ∅ = 0 := by change liftRank c (rank i ∅) = 0; rw [z i]; simp [liftRank]
  exact ⟨⟨e.ge,fun _ _ h => (ord hc).monotone (ranks offers h)⟩,e⟩

lemma bad0 {c : ℝ} (hc : 0 ≤ c) {σ : Allocation} (rev : is_reefx_allocation (val c) σ) :
    (¬ ({0,1,2} : Goods) ⊆ bundle_of σ 0) ∧
    (¬ ({0,1,3} : Goods) ⊆ bundle_of σ 0) ∧
    (¬ ({0,1,4} : Goods) ⊆ bundle_of σ 0) ∧
    (¬ ({0,1,5} : Goods) ⊆ bundle_of σ 0) ∧
    (¬ ({0,1,6} : Goods) ⊆ bundle_of σ 0) ∧
    (¬ ({2,3} : Goods) ⊆ bundle_of σ 0) ∧
    (¬ ({3,6} : Goods) ⊆ bundle_of σ 0) ∧
    (¬ ({4,5,6} : Goods) ⊆ bundle_of σ 0) := by
  have h := reverse_offer_conflict offers zeros hc (σ := σ) 0 1 2 (by decide) (by decide) (by decide) (rev 0)
  exact ⟨
    h {0,1,2} 2 0 0 5 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {0,1,3} 1 0 1 5 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {0,1,4} 4 0 0 5 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {0,1,5} 0 5 5 0 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {0,1,6} 6 0 0 5 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,3} 2 2 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {3,6} 6 6 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {4,5,6} 5 6 4 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

lemma bad1 {c : ℝ} (hc : 0 ≤ c) {σ : Allocation} (rev : is_reefx_allocation (val c) σ) :
    (¬ ({2,3,4} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({2,3,5} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({2,3,6} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({2,4,5} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({2,4,6} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({2,5,6} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({3,4,5} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({3,4,6} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({3,5,6} : Goods) ⊆ bundle_of σ 1) ∧
    (¬ ({4,5,6} : Goods) ⊆ bundle_of σ 1) := by
  have h := reverse_offer_conflict offers zeros hc (σ := σ) 1 0 2 (by decide) (by decide) (by decide) (rev 1)
  exact ⟨
    h {2,3,4} 4 2 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,3,5} 5 3 3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,3,6} 6 3 3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,4,5} 5 4 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,4,6} 6 4 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,5,6} 2 6 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {3,4,5} 4 5 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {3,4,6} 4 6 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {3,5,6} 5 6 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {4,5,6} 4 6 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

lemma bad2 {c : ℝ} (hc : 0 ≤ c) {σ : Allocation} (rev : is_reefx_allocation (val c) σ) :
    (¬ ({2,3,4} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({2,3,5} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({2,3,6} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({2,4,5} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({2,4,6} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({2,5,6} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({3,4,5} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({3,4,6} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({3,5,6} : Goods) ⊆ bundle_of σ 2) ∧
    (¬ ({4,5,6} : Goods) ⊆ bundle_of σ 2) := by
  have h := reverse_offer_conflict offers zeros hc (σ := σ) 2 0 1 (by decide) (by decide) (by decide) (rev 2)
  exact ⟨
    h {2,3,4} 4 3 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,3,5} 5 2 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,3,6} 6 3 3 2 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,4,5} 5 5 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,4,6} 6 2 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {2,5,6} 2 5 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {3,4,5} 4 4 1 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {3,4,6} 4 3 3 4 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {3,5,6} 5 6 3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    h {4,5,6} 4 5 1 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

lemma low {c : ℝ} (hc : 0 ≤ c) {σ : Allocation} (rev : is_reefx_allocation (val c) σ) :
    rank 0 (bundle_of σ 0) ≤ 1 := by
  by_contra! high
  obtain ⟨e,he,sub,v⟩ := attain offers zeros 0 (bundle_of σ 0)
  have large : ∀ d ∈ offers 0, 1 < d.2 →
      d.1 = {0,1} ∨ d.1 = {2,3} ∨ d.1 = {3,6} ∨ d.1 = {4,5,6} := by decide +kernel
  have b := bad0 hc rev
  have pair : ({0,1} : Goods) ⊆ bundle_of σ 0 := by
    rcases large e he (high.trans_le v) with t|t|t|t <;> rw [t] at sub <;> tauto
  have a := bad1 hc rev
  have z := bad2 hc rev
  simp only [insert_subset_iff,singleton_subset_iff,bundle_of,mem_filter,mem_univ,true_and] at a b z pair
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have p2 := three (σ 2)
  have p3 := three (σ 3)
  have p4 := three (σ 4)
  have p5 := three (σ 5)
  have p6 := three (σ 6)
  grind

lemma fair {c : ℝ} (hc : 0 ≤ c) :
    ∀ i j : Fin 3, i ≠ j → ∀ g ∈ bundle_of witness j,
      val c i ((bundle_of witness j).erase g) ≤ val c i (bundle_of witness i) := by
  have h : ∀ i j : Fin 3, i ≠ j → ∀ g ∈ bundle_of witness j,
      rank i ((bundle_of witness j).erase g) ≤ rank i (bundle_of witness i) := by decide +kernel
  exact fun i j ne g hg => (ord hc).monotone (h i j ne g hg)

lemma floorShare {c : ℝ} (hc : 0 ≤ c) : 2 + c ≤ maximin_share (val c 0) 3 := by
  have h : ∀ i, 2 ≤ rank 0 (bundle_of division i) := by decide +kernel
  refine le_trans ?_ (le_ciSup (Set.finite_range
    (fun P : Allocation => ⨅ i : Fin 3, val c 0 (bundle_of P i))).bddAbove division)
  apply le_ciInf
  intro i
  have eq : (2 : ℝ) + c = liftRank c 2 := by norm_num [liftRank]
  exact eq.trans_le ((ord hc).monotone (h i))

end ReverseShare

theorem reefx_no_prescribed_mms_fraction (α : ℝ) (ha : 0 < α) :
    ∃ v : Fin 3 → Finset (Fin 7) → ℝ,
      (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
      0 < maximin_share (v 0) 3 ∧
      (∃ τ : Fin 7 → Fin 3, ∀ i j : Fin 3, i ≠ j → ∀ g ∈ bundle_of τ j,
        v i ((bundle_of τ j).erase g) ≤ v i (bundle_of τ i)) ∧
      ∀ σ : Fin 7 → Fin 3, is_reefx_allocation v σ →
        v 0 (bundle_of σ 0) < α * maximin_share (v 0) 3 := by
  have hc : 0 ≤ α⁻¹ := by positivity
  have h := ReverseShare.floorShare hc
  refine ⟨ReverseShare.val α⁻¹,ReverseShare.valued hc,
    lt_of_lt_of_le (by positivity) h,⟨_,ReverseShare.fair hc⟩,?_⟩
  intro σ rev
  have low : ReverseShare.val α⁻¹ 0 (bundle_of σ 0) ≤ 1 := by
    have b := ReverseShare.low hc rev
    exact ((ReverseOffer.ord hc).monotone b).trans (by norm_num [ReverseOffer.liftRank])
  refine low.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h ha.le))
  rw [mul_add,mul_inv_cancel₀ ha.ne']
  linarith
