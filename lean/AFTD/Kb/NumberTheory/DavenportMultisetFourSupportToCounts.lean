import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum

/-!
# davenport_multiset_four_support_to_counts

Topic: elementary_number_theory   Node: 2679bcebd710

Provenance: helper lemma.

A multiset with four distinct support vectors can be enumerated injectively and reconstructed from positive multiplicities.
-/

theorem davenport_multiset_four_support_to_counts
    (s : Multiset (ℤ × ℤ)) (hsupport : s.toFinset.card = 4) :
    ∃ (v : Fin 4 → ℤ × ℤ) (x : Fin 4 → ℕ), Function.Injective v ∧
      (∀ i, 0 < x i) ∧ (∀ i, v i ∈ s) ∧
      s = ∑ i, Multiset.replicate (x i) (v i) ∧ s.card = ∑ i, x i := by
  classical
  let e : Fin 4 ≃ s.toFinset := (Finset.equivFinOfCardEq hsupport).symm
  let v : Fin 4 → ℤ × ℤ := fun i => (e i).val
  have hv (i) : v i ∈ s := Multiset.mem_toFinset.mp (e i).property
  refine ⟨v,fun i => s.count (v i),Subtype.val_injective.comp e.injective,
    fun i => Multiset.count_pos.mpr (hv i),hv,?_,?_⟩
  · conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq s]
    rw [← Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,v] using
      (e.sum_comp (fun p : s.toFinset => s.count p.val • ({p.val} : Multiset (ℤ × ℤ)))).symm
  · calc
      s.card = ∑ p ∈ s.toFinset, s.count p := (Multiset.toFinset_sum_count_eq s).symm
      _ = ∑ p : s.toFinset, s.count p.val := (Finset.sum_coe_sort ..).symm
      _ = ∑ i, s.count (v i) := (e.sum_comp (fun p : s.toFinset => s.count p.val)).symm
