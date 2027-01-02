import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_three_two_spare_pair_loss

Topic: fair_division   Node: e8935720f93d

Provenance: original. Related work: OP-7, IN-3999. Sharpness of efx_three_small_deletion_completion. Compare the seven-good partial EFX welfare examples in arXiv:2002.05119 Tables 3 and 4, the two reference bundles in arXiv:2612.45371 Theorem 11, and efx_three_envy_free_loss. Here every singleton is below a common floor, and all three initial bundles have size two.

Existential statement. There exist a real-valued item valuation profile u on three agents and eight goods and an assignment X of bundles to the three agents satisfying the following conjunction. For all agents i and goods g, 0 < u(i,g) < 1000. X is a partial allocation with pairwise disjoint bundles. Each X(i) has cardinality two and is worth strictly more than 1000 to agent i. For all i,j, i values X(i) strictly less than X(j) if and only if i=0 and j=1. For every i,j including equal indices and every x in X(j), the sum to i of X(j) minus x is at most the sum to i of X(i). Finally no complete allocation of the eight goods is EFX for u and gives each i additive value at least 1000. Both u and X are existentially quantified.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace EfxTwoExtra
open Finset

def v : Fin 3 → Fin 8 → ℕ :=
  ![![940,70,180,10,20,20,520,520],
    ![10,20,10,900,200,200,525,525],
    ![600,10,310,700,250,250,1,1]]

def X : Fin 3 → Finset (Fin 8) := ![{0,1},{6,7},{2,3}]
def payval (i : Fin 3) (S : Finset (Fin 8)) : ℕ := ∑ g ∈ S, v i g
noncomputable def u (i : Fin 3) (g : Fin 8) : ℝ := v i g

lemma castVal (i : Fin 3) (S : Finset (Fin 8)) :
    additive_valuation (u i) S = (payval i S : ℝ) := by
  simp [additive_valuation,payval,u]

variable {σ : Fin 8 → Fin 3} {i : Fin 3}
def Safe (σ : Fin 8 → Fin 3) (i : Fin 3) :=
  ∀ j, i ≠ j → ∀ x ∈ bundle_of σ j, payval i ((bundle_of σ j).erase x) ≤ payval i (bundle_of σ i)

lemma upper (T : Finset (Fin 8)) (avoid : ∀ g ∈ T, σ g ≠ i) :
    payval i (bundle_of σ i) ≤ payval i (univ \ T) := by
  apply sum_le_sum_of_subset
  exact fun g h => mem_sdiff.mpr ⟨mem_univ _,fun t => avoid g t (mem_filter.mp h).2⟩

lemma cost (h : 1000 ≤ payval i (bundle_of σ i)) (T : Finset (Fin 8))
    (low : payval i (univ \ T) < 1000) : ¬ (∀ g ∈ T, σ g ≠ i) :=
  fun e => low.not_ge (h.trans (upper T e))

lemma object (h : Safe σ i) (j : Fin 3) (ne : i ≠ j) (x : Fin 8) (T Z : Finset (Fin 8))
    (no : x ∉ Z) (win : payval i (univ \ T) < payval i Z) :
    (∀ g ∈ T, σ g ≠ i) → σ x = j → (∀ g ∈ Z, σ g = j) → False := by
  intro t e z
  have zx : Z ⊆ (bundle_of σ j).erase x := by
    intro g hg
    exact mem_erase.mpr ⟨fun v => no (v ▸ hg), mem_filter.mpr ⟨mem_univ _,z g hg⟩⟩
  have b : payval i Z ≤ payval i ((bundle_of σ j).erase x) := sum_le_sum_of_subset zx
  exact win.not_ge ((b.trans (h j ne x (mem_filter.mpr ⟨mem_univ _,e⟩))).trans (upper T t))

lemma impossible (σ : Fin 8 → Fin 3) (sat : ∀ i, Safe σ i)
    (pay : ∀ i, 1000 ≤ payval i (bundle_of σ i)) : False := by
  have h0 := cost (pay 0) {0,6} (by decide)
  have h1 := cost (pay 0) {0,7} (by decide)
  have h2 := cost (pay 1) {3,6} (by decide)
  have h3 := cost (pay 1) {3,7} (by decide)
  have h4 := cost (pay 2) {0,3} (by decide)
  have h5 := cost (pay 2) {0,2,4} (by decide)
  have h6 := cost (pay 2) {0,2,5} (by decide)
  have h7 := cost (pay 2) {2,3,4} (by decide)
  have h8 := cost (pay 2) {2,3,5} (by decide)
  have h9 := cost (pay 2) {3,4,5} (by decide)
  have h10 := cost (pay 0) {1,2,6,7} (by decide)
  have h11 := cost (pay 1) {4,5,6,7} (by decide)
  have h12 := object (sat 1) 2 (by decide) 5 {3,4,5} {3,4} (by decide) (by decide)
  have h13 := object (sat 1) 2 (by decide) 2 {2,3,4,5} {3,4} (by decide) (by decide)
  have h14 := object (sat 1) 2 (by decide) 2 {2,3,4,5} {3,5} (by decide) (by decide)
  have h15 := object (sat 2) 0 (by decide) 1 {0,1,4,5} {0,4,5} (by decide) (by decide)
  have h16 := object (sat 0) 2 (by decide) 4 {0,2,3,4,5} {0,2} (by decide) (by decide)
  have h17 := object (sat 0) 2 (by decide) 5 {0,2,3,4,5} {0,2} (by decide) (by decide)
  have h18 := object (sat 0) 1 (by decide) 4 {2,3,4,6,7} {6,7} (by decide) (by decide)
  have h19 := object (sat 0) 1 (by decide) 5 {2,3,5,6,7} {6,7} (by decide) (by decide)
  simp only [forall_mem_insert,mem_singleton,forall_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have all : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have g := all (σ 4)
  have h := all (σ 5)
  have ne01 : (0:Fin 3) ≠ 1 := by decide
  have ne12 : (1:Fin 3) ≠ 2 := by decide
  have ne02 : (0:Fin 3) ≠ 2 := by decide
  grind (splits := 40) only

end EfxTwoExtra
open EfxTwoExtra Finset

theorem efx_three_two_spare_pair_loss :
    ∃ (u : Fin 3 → Fin 8 → ℝ) (X : Fin 3 → Finset (Fin 8)),
      (∀ i g, 0 < u i g ∧ u i g < 1000) ∧ is_partial_allocation X ∧
      (∀ i, (X i).card = 2 ∧ 1000 < additive_valuation (u i) (X i)) ∧
      (∀ i j, additive_valuation (u i) (X i) < additive_valuation (u i) (X j) ↔
        i = 0 ∧ j = 1) ∧
      (∀ i j, ∀ x ∈ X j, additive_valuation (u i) ((X j).erase x) ≤
        additive_valuation (u i) (X i)) ∧
      ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i, 1000 ≤ additive_valuation (u i) (bundle_of σ i) := by
  refine ⟨u,X,?_,?_,?_,?_,?_,?_⟩
  · have h : ∀ i g, 0 < v i g ∧ v i g < 1000 := by decide
    intro i g
    unfold u
    exact_mod_cast h i g
  · unfold is_partial_allocation
    decide
  · have h : ∀ i, (X i).card = 2 ∧ 1000 < payval i (X i) := by decide
    intro i
    rw [castVal]
    exact_mod_cast h i
  · have h : ∀ i j, payval i (X i) < payval i (X j) ↔ i = 0 ∧ j = 1 := by decide
    intro i j
    rw [castVal,castVal,Nat.cast_lt]
    exact h i j
  · have h : ∀ i j, ∀ x ∈ X j, payval i ((X j).erase x) ≤ payval i (X i) := by decide
    intro i j x hx
    rw [castVal,castVal,Nat.cast_le]
    exact h i j x hx
  rintro ⟨σ,e,p⟩
  apply impossible σ
  · intro i j ij x hx
    have h := e i j ij x hx
    rwa [castVal,castVal,Nat.cast_le] at h
  intro i
  have h := p i
  rw [castVal] at h
  exact_mod_cast h
