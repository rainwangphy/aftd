import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# eefx_exclusive_forward_stall

Topic: fair_division   Node: b009c61bd956

Provenance: original. Related work: OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Experiment 95786. Counterexample to freezing a bundle acceptable to a unique forward owner with a reverse witness.

Consider the specific positive additive profile ExclusiveSeat.v on agents 0,1,2 and goods 0,1,2,3 with weights (8,1,3,1), (3,8,1,1), (1,3,1,8). For every i, ExclusiveSeat.v i is monotone and evaluates the empty set to zero. For every i the singleton {2} is an EEFX bundle for i at factor one and three agents exactly when i is zero. There is an allocation giving {2} to zero where each other agent weakly prefers her own bundle to {2} after any single deletion. Nevertheless every assignment giving precisely {2} to zero fails is_reefx_allocation for this profile. There exists an assignment satisfying EFX, meaning that for all distinct agents i and j and every good g held by j, agent i weakly prefers her own bundle to the bundle of j after removing g.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace ExclusiveSeat
open Finset

def weight : Fin 3 → Fin 4 → ℕ := ![![8,1,3,1], ![3,8,1,1], ![1,3,1,8]]
def score (i : Fin 3) (S : Finset (Fin 4)) := ∑ g ∈ S, weight i g
noncomputable def v (i : Fin 3) (S : Finset (Fin 4)) : ℝ := score i S
def part : Fin (3-1) → Finset (Fin 4) := ![{0}, {1,3}]
def fav : Fin 3 → Fin 4 := ![0,1,3]
def actual : Fin 4 → Fin 3 := ![0,1,0,2]

lemma v_le_iff {i : Fin 3} {S T : Finset (Fin 4)} :
    v i S ≤ v i T ↔ score i S ≤ score i T := by
  unfold v
  exact Nat.cast_le

lemma valMono (i : Fin 3) : is_monotone_valuation (v i) := by
  refine ⟨by simp [v, score], fun S T h => v_le_iff.mpr ?_⟩
  exact sum_le_sum_of_subset (f := weight i) h

lemma only_zero (i : Fin 3) : is_alpha_eefx_bundle (v i) 3 1 {2} ↔ i = 0 := by
  constructor
  · rintro ⟨Y, _, cover, fair⟩
    by_contra hi
    have place (x : Fin 4) (hx : x ≠ 2) : ∃ p, x ∈ Y p := by
      have hx' : x ∈ univ.biUnion Y := by rw [cover]; simp [hx]
      obtain ⟨p, _, hp⟩ := mem_biUnion.mp hx'
      exact ⟨p, hp⟩
    have low (p : Fin (3-1)) (x y : Fin 4) (ne : x ≠ y) (hx : x ∈ Y p) (hy : y ∈ Y p) :
        weight i x ≤ weight i 2 := by
      have hf := fair p y hy
      rw [one_mul] at hf
      have hs : {x} ⊆ (Y p).erase y := singleton_subset_iff.mpr (mem_erase.mpr ⟨ne, hx⟩)
      simpa [score] using v_le_iff.mp (((valMono i).2 _ _ hs).trans hf)
    have noPair : ∀ j : Fin 3, j ≠ 0 → ∀ x y : Fin 4, x ≠ 2 → y ≠ 2 → x ≠ y →
        weight j x ≤ weight j 2 → weight j y ≤ weight j 2 → False := by decide +kernel
    have block (p : Fin (3-1)) (x y : Fin 4) (hx : x ≠ 2) (hy : y ≠ 2) (ne : x ≠ y)
        (a : x ∈ Y p) (b : y ∈ Y p) : False :=
      noPair i hi x y hx hy ne (low p x y ne a b) (low p y x ne.symm b a)
    obtain ⟨p, hp⟩ := place 0 (by decide)
    obtain ⟨q, hq⟩ := place 1 (by decide)
    obtain ⟨r, hr⟩ := place 3 (by decide)
    have collide : ∀ a b c : Fin (3-1), a = b ∨ a = c ∨ b = c := by decide
    rcases collide p q r with h|h|h
    · subst q
      exact block p 0 1 (by decide) (by decide) (by decide) hp hq
    · subst r
      exact block p 0 3 (by decide) (by decide) (by decide) hp hr
    · subst r
      exact block q 1 3 (by decide) (by decide) (by decide) hq hr
  · rintro rfl
    refine ⟨part, by decide +kernel, by decide +kernel, ?_⟩
    have h : ∀ p, ∀ g ∈ part p, score 0 ((part p).erase g) ≤ score 0 {2} := by decide +kernel
    intro p g hg
    rw [one_mul]
    exact v_le_iff.mpr (h p g hg)

lemma stuck (σ : Fin 4 → Fin 3) (hs : bundle_of σ 0 = {2}) : ¬is_reefx_allocation v σ := by
  intro rev
  have big : ∀ i, score i (univ.erase (fav i)) < score i {fav i} := by decide +kernel
  have force (i : Fin 3) (g : Fin 4) (e : σ g = σ (fav i)) (ne : fav i ≠ g) :
      i = σ (fav i) := by
    by_contra hi
    obtain ⟨Y, hY, ok⟩ := rev (σ (fav i))
    have hf : fav i ∈ bundle_of σ (σ (fav i)) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hg : g ∈ bundle_of σ (σ (fav i)) := mem_filter.mpr ⟨mem_univ _, e⟩
    have small : {fav i} ⊆ (bundle_of σ (σ (fav i))).erase g :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨ne, hf⟩)
    have outside : bundle_of Y i ⊆ univ.erase (fav i) := by
      intro x hx
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      rw [← hY] at hf
      exact hi ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hf).2)
    exact (not_le_of_gt (big i)) (v_le_iff.mp (((valMono i).2 _ _ small).trans
      ((ok i hi g hg).trans ((valMono i).2 _ _ outside))))
  have away (x : Fin 4) (hx : x ≠ 2) : σ x ≠ 0 := by
    intro e
    have h : x ∈ bundle_of σ 0 := mem_filter.mpr ⟨mem_univ _, e⟩
    rw [hs] at h
    exact hx (mem_singleton.mp h)
  have col : ∀ a b c : Fin 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a = b ∨ a = c ∨ b = c := by decide
  have nz := away 0 (by decide)
  rcases col (σ 0) (σ 1) (σ 3) nz (away 1 (by decide)) (away 3 (by decide)) with e|e|e
  · exact nz (force 0 1 e.symm (by decide)).symm
  · exact nz (force 0 3 e.symm (by decide)).symm
  · have h₁ : (1 : Fin 3) = σ 1 := force 1 3 e.symm (by decide)
    have h₂ : (2 : Fin 3) = σ 3 := force 2 1 e (by decide)
    exact (by decide : (1 : Fin 3) ≠ 2) (h₁.trans (e.trans h₂.symm))

end ExclusiveSeat

open ExclusiveSeat

theorem eefx_exclusive_forward_stall :
    (∀ i, is_monotone_valuation (v i) ∧ v i ∅ = 0) ∧
    (∀ i, is_alpha_eefx_bundle (v i) 3 1 {2} ↔ i = 0) ∧
    (∃ Y : Fin 4 → Fin 3, bundle_of Y 0 = {2} ∧
      ∀ i : Fin 3, i ≠ 0 → ∀ g ∈ ({2} : Finset (Fin 4)), v i (({2} : Finset (Fin 4)).erase g) ≤ v i (bundle_of Y i)) ∧
    (∀ σ : Fin 4 → Fin 3, bundle_of σ 0 = {2} → ¬is_reefx_allocation v σ) ∧
    ∃ τ : Fin 4 → Fin 3, ∀ i j : Fin 3, i ≠ j → ∀ g ∈ bundle_of τ j,
      v i ((bundle_of τ j).erase g) ≤ v i (bundle_of τ i) := by
  refine ⟨fun i => ⟨valMono i, by simp [v, score]⟩, only_zero, ?_, stuck, ?_⟩
  · refine ⟨![1,2,0,2], by decide +kernel, ?_⟩
    intro i _ g hg
    obtain rfl := Finset.mem_singleton.mp hg
    rw [Finset.erase_singleton]
    exact (valMono i).2 ∅ _ (Finset.empty_subset _)
  · have h : ∀ i j : Fin 3, i ≠ j → ∀ g ∈ bundle_of actual j,
        score i ((bundle_of actual j).erase g) ≤ score i (bundle_of actual i) := by decide +kernel
    exact ⟨actual, fun i j ne g hg => v_le_iff.mpr (h i j ne g hg)⟩
