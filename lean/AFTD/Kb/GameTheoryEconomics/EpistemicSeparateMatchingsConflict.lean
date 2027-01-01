import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_separate_matchings_conflict

Topic: fair_division   Node: c5e27377010d

Provenance: original. Related work: OP-4721, IN-3686. Joint epistemic EFX and reverse epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. The one-bundle result epistemic_joint_bundle_owner suggests matching a fixed partition. Experiments 97330, 97333, 97338 and 97339 show the limitation. The restriction to that partition is essential.

There exist strictly positive integer item weights for three additive agents on five goods, an EEFX allocation X at factor one with three nonempty bundles and a reverse epistemic EFX allocation Y each of whose bundles is a bundle of X. Every allocation whose bundles all occur in X fails to satisfy the two guarantees together.
-/

namespace SeparateSeats
open Finset
set_option maxHeartbeats 1200000
def w : Fin 3 → Fin 5 → ℕ := ![![2,1,1,1,3],![3,1,1,1,8],![6,1,2,1,1]]
def z (i : Fin 3) (S : Finset (Fin 5)) := ∑ g ∈ S, w i g
noncomputable def v (i : Fin 3) := additive_valuation (fun g => (w i g : ℝ))
def X : Fin 5 → Fin 3 := ![0,1,2,0,1]
def Y : Fin 5 → Fin 3 := ![2,1,0,2,1]
def F : Fin 3 → Fin (3-1) → Finset (Fin 5) := ![![{1,4},{2}],![{0,3},{2}],![{0},{1,3,4}]]
def D : Fin 3 → Fin 5 → Fin 3 := ![Y,X,![2,0,0,2,1]]

lemma v_le {i S T} : v i S ≤ v i T ↔ z i S ≤ z i T := by
  unfold v additive_valuation z
  simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ) (m := ∑ g ∈ S, w i g) (n := ∑ g ∈ T, w i g))

lemma front : is_alpha_eefx_allocation v 1 X := by
  have h : ∀ i, (∀ p q, p ≠ q → Disjoint (F i p) (F i q)) ∧
      univ.biUnion (F i) = univ \ bundle_of X i ∧
      ∀ p, ∀ g ∈ F i p, z i ((F i p).erase g) ≤ z i (bundle_of X i) := by decide +kernel
  intro i
  refine ⟨F i,(h i).1,(h i).2.1,?_⟩
  intro p g hg
  rw [one_mul]
  exact v_le.mpr ((h i).2.2 p g hg)

lemma back : is_reefx_allocation v Y := by
  have h : ∀ i, bundle_of (D i) i = bundle_of Y i ∧
      ∀ j, j ≠ i → ∀ g ∈ bundle_of Y i,
        z j ((bundle_of Y i).erase g) ≤ z j (bundle_of (D i) j) := by decide +kernel
  exact fun i => ⟨D i,(h i).1,fun j ne g hg => v_le.mpr ((h i).2 _ ne _ hg)⟩

lemma fails : ¬ is_alpha_eefx_bundle (v 0) 3 1 {2} := by
  rintro ⟨A,_,cover,ok⟩
  have loc (g : Fin 5) (ng : g ≠ 2) : ∃ i, g ∈ A i := by
    have h : g ∈ univ.biUnion A := by rw [cover]; simp [ng]
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨i,hi⟩
  have sep {g h : Fin 5} (big : z 0 {2} < z 0 {g}) (ne : g ≠ h)
      {i j} (a : g ∈ A i) (b : h ∈ A j) : i ≠ j := by
    rintro rfl
    have sub : ({g} : Finset (Fin 5)) ⊆ (A i).erase h :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,a⟩)
    have lt := ok i h b
    rw [one_mul] at lt
    exact big.not_ge ((sum_le_sum_of_subset (f := w 0) sub).trans (v_le.mp lt))
  obtain ⟨i,hi⟩ := loc 0 (by decide)
  obtain ⟨j,hj⟩ := loc 4 (by decide)
  obtain ⟨k,hk⟩ := loc 1 (by decide)
  have h : ∀ x y z : Fin (3-1), x = y ∨ x = z ∨ y = z := by decide
  rcases h i j k with e|e|e
  · exact sep (by decide) (by decide) hi hj e
  · exact sep (by decide) (by decide) hi hk e
  · exact sep (by decide) (by decide) hj hk e

lemma only (σ : Fin 5 → Fin 3) (rev : is_reefx_allocation v σ) :
    bundle_of σ 0 ≠ {0,3} ∧ bundle_of σ 0 ≠ {1,4} := by
  obtain ⟨τ,own,pay⟩ := rev 0
  have cap (i : Fin 3) (ne : i ≠ 0) (g : Fin 5) (hg : g ∈ bundle_of σ 0) :
      z i ((bundle_of σ 0).erase g) ≤ z i (univ \ bundle_of σ 0) := by
    apply (v_le.mp (pay i ne g hg)).trans
    apply sum_le_sum_of_subset
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [← own]
    exact fun hx' => ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
  constructor
  · intro e
    have h := cap 2 (by decide) 3 (by rw [e]; decide)
    rw [e] at h
    exact (by decide : ¬ z 2 (({0,3} : Finset (Fin 5)).erase 3) ≤ z 2 (univ \ {0,3})) h
  · intro e
    have h := cap 1 (by decide) 1 (by rw [e]; decide)
    rw [e] at h
    exact (by decide : ¬ z 1 (({1,4} : Finset (Fin 5)).erase 1) ≤ z 1 (univ \ {1,4})) h

end SeparateSeats

open SeparateSeats

theorem epistemic_separate_matchings_conflict :
    ∃ w : Fin 3 → Fin 5 → ℕ, (∀ i g, 0 < w i g) ∧
    ∃ X Y : Fin 5 → Fin 3,
      (∀ i, ∃ j, bundle_of Y i = bundle_of X j) ∧
      (∀ i, (bundle_of X i).Nonempty) ∧
      is_alpha_eefx_allocation (fun i => additive_valuation (fun g => (w i g : ℝ))) 1 X ∧
      is_reefx_allocation (fun i => additive_valuation (fun g => (w i g : ℝ))) Y ∧
      ∀ σ : Fin 5 → Fin 3, (∀ i, ∃ j, bundle_of σ i = bundle_of X j) →
        ¬ (is_alpha_eefx_allocation (fun i => additive_valuation (fun g => (w i g : ℝ))) 1 σ ∧
          is_reefx_allocation (fun i => additive_valuation (fun g => (w i g : ℝ))) σ) := by
  refine ⟨w,by decide,X,Y,by decide +kernel,by decide +kernel,front,back,?_⟩
  rintro σ hs ⟨f,b⟩
  obtain ⟨j,hj⟩ := hs 0
  have h : ∀ j, bundle_of X j = {0,3} ∨ bundle_of X j = {1,4} ∨ bundle_of X j = {2} := by
    decide +kernel
  rcases h j with e|e|e
  · exact (only σ b).1 (hj.trans e)
  · exact (only σ b).2 (hj.trans e)
  · exact fails ((hj.trans e) ▸ f 0)
