import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement

/-!
# ef1_po_mixed_manna_nonnegative

Topic: fair_division   Node: 8b7d1dd448b7

Provenance: formalization of a published result. Source: The Surprising Frontier of Fairness and Efficiency for Mixed Manna, Theorem 4 and its proof, https://www.cs.toronto.edu/~nisarg/papers/ixef1-fpo.pdf . The proof here uses a common small positive shift to obtain the two-agent product comparisons.

For finite agent and item types with decidable equality and arbitrary real additive singleton values, assume some complete allocation gives each agent nonnegative own utility. Then some complete allocation gives each agent nonnegative own utility, is Pareto optimal among all complete allocations, and for every ordered pair i,j the value to i of the bundle of j is at most that of i’s own bundle either already or after deleting a single item from the bundle of j.
-/

namespace MixedManna
open Finset
variable {N M : Type} [Fintype M] [DecidableEq M] [DecidableEq N]

noncomputable abbrev value (v : N → M → ℝ) (a : M → N) (i j : N) :=
  ∑ g ∈ allocation_bundle a j, v i g

theorem transfer (v : N → M → ℝ) (a : M → N) (i j : N) (hij : i ≠ j)
    (t : Finset M) (ht : t ⊆ allocation_bundle a j) :
    ∃ b : M → N, value v b i i = value v a i i + ∑ g ∈ t, v i g ∧
      value v b j j = value v a j j - ∑ g ∈ t, v j g ∧
      ∀ k, k ≠ i → k ≠ j → value v b k k = value v a k k := by
  let b := fun g => if g ∈ t then i else a g
  have he (g) (hg : g ∈ t) : a g = j := (mem_filter.mp (ht hg)).2
  have hi : allocation_bundle b i = allocation_bundle a i ∪ t := by
    ext g
    by_cases hg : g ∈ t <;> simp [allocation_bundle,b,hg]
  have hj : allocation_bundle b j = allocation_bundle a j \ t := by
    ext g
    by_cases hg : g ∈ t <;> simp [allocation_bundle,b,hg,hij]
  have hd : Disjoint (allocation_bundle a i) t := by
    refine disjoint_left.mpr ?_
    intro g hg hg'
    exact hij ((mem_filter.mp hg).2.symm.trans (he g hg'))
  refine ⟨b, ?_, ?_, ?_⟩
  · simp only [value, hi, sum_union hd]
  · simp only [value, hj, sum_sdiff_eq_sub ht]
  · intro k hki hkj
    have hk : allocation_bundle b k = allocation_bundle a k := by
      ext g
      by_cases hg : g ∈ t
      · simp [allocation_bundle,b,hg,he g hg,Ne.symm hki,Ne.symm hkj]
      · simp [allocation_bundle,b,hg]
    simp only [value, hk]

omit [DecidableEq M] in
theorem sink [Fintype N] [Nonempty N] (v : N → M → ℝ) (a : M → N)
    (hp : ¬ ∃ b : M → N, (∀ i, value v a i i ≤ value v b i i) ∧
      ∃ i, value v a i i < value v b i i) :
    ∃ i, ∀ j, value v a i j ≤ value v a i i := by
  by_contra! hn
  obtain ⟨p, h, j, hj⟩ := finite_envy_cycle_improvement
    (fun i j => value v a j i - value v a j j) (by simpa using hn)
  have he (i) : allocation_bundle (fun g => p (a g)) (p i) = allocation_bundle a i := by
    ext g
    simp [allocation_bundle]
  apply hp
  refine ⟨fun g => p (a g), ?_, p j, ?_⟩
  · intro k
    obtain ⟨i, rfl⟩ := p.surjective k
    have hi := h i
    simp only [value, he, sub_self, sub_nonneg] at hi ⊢
    exact hi
  · simp only [value, he, sub_self, sub_pos] at hj ⊢
    exact hj
end MixedManna

namespace MixedManna
open Finset

theorem deletion {M : Type} [DecidableEq M] (s : Finset M) (x y : M → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (hv : 0 < ∑ g ∈ s, y g)
    (hmove : ∀ t ⊆ s, 0 < ∑ g ∈ t, x g →
      (∑ g ∈ t, x g) * (∑ g ∈ s, y g) ≤ (u + ∑ g ∈ t, x g) * (∑ g ∈ t, y g)) :
    (∑ g ∈ s, x g) ≤ u ∨ ∃ g ∈ s, (∑ z ∈ s.erase g, x z) ≤ u := by
  classical
  by_contra! h
  obtain ⟨hw, hd⟩ := h
  let F := s.powerset.filter fun t => u < ∑ g ∈ t, x g
  obtain ⟨t, ht, least⟩ := F.exists_min_image card
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hw⟩⟩
  obtain ⟨hs, hx⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  have bounds (g : M) (hg : g ∈ t) :
      (∑ z ∈ t, x z) ≤ u + x g ∧ u + x g < ∑ z ∈ s, x z := by
    have small : (∑ z ∈ t.erase g, x z) ≤ u := by
      by_contra! big
      exact (card_erase_lt_of_mem hg).not_ge (least _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset g t).trans sub), big⟩))
    constructor
    · exact (sum_erase_add t x hg).symm.trans_le (add_le_add small le_rfl)
    · rw [← sum_erase_add s x (sub hg)]
      exact add_lt_add_of_lt_of_le (hd g (sub hg)) le_rfl
  have gap : (∑ z ∈ t, x z) < ∑ z ∈ s, x z := by
    obtain ⟨g, hg⟩ := nonempty_of_ne_empty (show t ≠ ∅ from by
      intro he
      rw [he, sum_empty] at hx
      exact hu.not_gt hx)
    exact (bounds g hg).1.trans_lt (bounds g hg).2
  have lower : (∑ z ∈ t, x z) * (∑ z ∈ s, y z) ≤
      (∑ z ∈ s, x z) * (∑ z ∈ t, y z) := by
    rw [sum_mul t x _, mul_sum t y _]
    refine sum_le_sum fun g hg => ?_
    obtain ⟨lo, hi⟩ := bounds g hg
    have pos : 0 < x g := by linarith only [lo, hx]
    have one := hmove {g} (singleton_subset_iff.mpr (sub hg)) (by simpa using pos)
    rw [sum_singleton, sum_singleton] at one
    have yp := pos_of_mul_pos_right ((mul_pos pos hv).trans_le one) (add_nonneg hu pos.le)
    exact one.trans (mul_le_mul_of_nonneg_right hi.le yp.le)
  have cx : (∑ z ∈ s \ t, x z) = (∑ z ∈ s, x z) - ∑ z ∈ t, x z :=
    eq_sub_of_add_eq (sum_sdiff sub)
  have cy : (∑ z ∈ s \ t, y z) = (∑ z ∈ s, y z) - ∑ z ∈ t, y z :=
    eq_sub_of_add_eq (sum_sdiff sub)
  have gt := sub_pos.mpr gap
  have upper := hmove (s \ t) sdiff_subset (by rw [cx]; exact gt)
  rw [cx, cy] at upper
  nlinarith only [mul_le_mul_of_nonneg_left upper (hu.trans hw.le),
    mul_le_mul_of_nonneg_left lower (add_nonneg hu gt.le),
    mul_pos (mul_pos (sub_pos.mpr hx) gt) hv]

end MixedManna

namespace MixedManna
open Finset Filter
open scoped Topology

theorem select {N A : Type} [Fintype N] [DecidableEq N] [Fintype A]
    (U : A → N → ℝ) (h : ∃ a, ∀ i, 0 ≤ U a i) :
    ∃ a, (∀ i, 0 ≤ U a i) ∧
      (¬ ∃ b, (∀ i, U a i ≤ U b i) ∧ ∃ i, U a i < U b i) ∧
      ∀ (b : A) (i j : N), i ≠ j →
        (∀ k, k ≠ i → k ≠ j → U b k = U a k) →
        U a i < U b i → 0 < U b j → U b i * U b j ≤ U a i * U a j := by
  classical
  have shifts : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ (a b : A) (i j : N),
      U a i * U a j < U b i * U b j →
      (U a i + d) * (U a j + d) < (U b i + d) * (U b j + d) := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases e : U a i * U a j < U b i * U b j
    · have c (x : A) : ContinuousAt (fun d => (U x i + d) * (U x j + d)) (0 : ℝ) := by
        fun_prop
      exact ((c a).eventually_lt (c b) (by simpa using e)).mono fun _ t _ => t
    · exact Eventually.of_forall fun _ t => (e t).elim
  have pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hs⟩ := (pos.and (shifts.filter_mono nhdsWithin_le_nhds)).exists
  let S := univ.filter fun a => ∀ i, 0 ≤ U a i
  have mem (x : A) : x ∈ S ↔ ∀ i, 0 ≤ U x i := by simp [S]
  obtain ⟨x, hx⟩ := h
  obtain ⟨a, ha, best⟩ := exists_max_image S (fun b => ∏ k, (U b k + d))
    ⟨x, (mem x).mpr hx⟩
  have na := (mem a).mp ha
  have pa (k : N) := add_pos_of_nonneg_of_pos (na k) hd
  refine ⟨a, na, ?_, ?_⟩
  · rintro ⟨b, hab, i, hi⟩
    apply (best b ((mem b).mpr fun k => (na k).trans (hab k))).not_gt
    exact prod_lt_prod (fun k _ => pa k) (fun k _ => add_le_add (hab k) le_rfl)
      ⟨i, mem_univ i, add_lt_add_of_lt_of_le hi le_rfl⟩
  · intro b i j hij other hi hj
    have hb : b ∈ S := by
      apply (mem b).mpr
      intro k
      by_cases ik : k = i
      · exact ik.symm ▸ (na i).trans hi.le
      by_cases jk : k = j
      · exact jk.symm ▸ hj.le
      rw [other k ik jk]
      exact na k
    by_contra! lt
    apply (best b hb).not_gt
    have hj' : j ∈ (univ : Finset N).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    have split_prod (y : A) : (∏ k, (U y k + d)) =
        (U y i + d) * (U y j + d) * ∏ k ∈ (univ.erase i).erase j, (U y k + d) := by
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase _ _ hj', mul_assoc]
    have same : (∏ k ∈ (univ.erase i).erase j, (U b k + d)) =
        ∏ k ∈ (univ.erase i).erase j, (U a k + d) := by
      refine prod_congr rfl fun k hk => ?_
      rw [other k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    rw [split_prod a, split_prod b, same]
    exact mul_lt_mul_of_pos_right (hs a b i j lt) (prod_pos fun k _ => pa k)

end MixedManna

open MixedManna Finset

theorem ef1_po_mixed_manna_nonnegative {N M : Type} [Fintype N] [DecidableEq N]
    [Fintype M] [DecidableEq M] (v : N → M → ℝ)
    (h : ∃ a : M → N, ∀ i, 0 ≤ ∑ g ∈ allocation_bundle a i, v i g) :
    ∃ a : M → N, (∀ i, 0 ≤ ∑ g ∈ allocation_bundle a i, v i g) ∧
      (∀ i j, (∑ g ∈ allocation_bundle a j, v i g) ≤ (∑ g ∈ allocation_bundle a i, v i g) ∨
        ∃ x ∈ allocation_bundle a j,
          (∑ g ∈ (allocation_bundle a j).erase x, v i g) ≤ (∑ g ∈ allocation_bundle a i, v i g)) ∧
      ¬ ∃ b : M → N, (∀ i, (∑ g ∈ allocation_bundle a i, v i g) ≤ (∑ g ∈ allocation_bundle b i, v i g)) ∧
        ∃ i, (∑ g ∈ allocation_bundle a i, v i g) < (∑ g ∈ allocation_bundle b i, v i g) := by
  obtain ⟨a, ha, hp, hm⟩ := MixedManna.select (fun a i => value v a i i) h
  refine ⟨a, ha, ?_, hp⟩
  intro i j
  by_cases hij : i = j
  · subst j
    exact Or.inl le_rfl
  by_cases hj : 0 < value v a j j
  · apply MixedManna.deletion _ _ _ _ (ha i) hj
    intro t ht hx
    obtain ⟨b, hi', hj', hk⟩ := transfer v a i j hij t ht
    by_cases hpos : 0 < value v b j j
    · have e := hm b i j hij hk (hi'.symm ▸ lt_add_of_pos_right _ hx) hpos
      rw [hi', hj'] at e
      change (∑ g ∈ t, v i g) * value v a j j ≤
        (value v a i i + ∑ g ∈ t, v i g) * ∑ g ∈ t, v j g
      linarith only [e]
    · have e : value v a j j ≤ ∑ g ∈ t, v j g := by linarith only [hpos,hj']
      exact mul_le_mul (le_add_of_nonneg_left (ha i)) e hj.le (add_nonneg (ha i) hx.le)
  · left
    by_contra! he
    obtain ⟨b, hi', hj', hk⟩ := transfer v a i j hij (allocation_bundle a j) (Subset.refl _)
    have hlt : value v a i i < value v b i i := by
      rw [hi']
      exact lt_add_of_pos_right _ ((ha i).trans_lt he)
    refine hp ⟨b, ?_, i, hlt⟩
    intro k
    by_cases hki : k = i
    · subst k
      exact hlt.le
    by_cases hkj : k = j
    · subst k
      rw [hj']
      change value v a j j ≤ value v a j j - value v a j j
      linarith only [hj]
    exact (hk k hki hkj).symm.le
