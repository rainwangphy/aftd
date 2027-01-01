import AFTD.Prelude

/-!
# finite_union_complement_product

Topic: graphs   Node: 37f3c1bb58d8

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For a finite indexed family of finite sets A(i), let w be nonnegative point weights. If the total weight in each A(i) is at most q(i) ≤ 1, the product of 1−q(i) over indices is at most the product of 1−w(y) over distinct points of the union.
-/

theorem finite_union_complement_product {ι β : Type*} [DecidableEq β]
    (s : Finset ι) (A : ι → Finset β) (w : β → ℝ) (q : ι → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hq : ∀ i ∈ s, q i ≤ 1)
    (cap : ∀ i ∈ s, (∑ y ∈ A i, w y) ≤ q i) :
    (∏ i ∈ s, (1 - q i)) ≤ ∏ y ∈ s.biUnion A, (1 - w y) := by
  classical
  have pos (y : β) (hy : y ∈ s.biUnion A) : 0 ≤ 1 - w y := by
    obtain ⟨i,hi,hyi⟩ := Finset.mem_biUnion.mp hy
    have le := Finset.single_le_sum (s := A i) (f := w) (fun y _ => hw y) hyi
    exact sub_nonneg.mpr ((le.trans (cap i hi)).trans (hq i hi))
  have single (T : Finset β) (sub : T ⊆ s.biUnion A) :
      1 - (∑ y ∈ T, w y) ≤ ∏ y ∈ T, (1 - w y) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert y T hy ih =>
      have ih' := ih (fun z hz => sub (Finset.mem_insert_of_mem hz))
      have hmul := mul_le_mul_of_nonneg_left ih' (pos y (sub (Finset.mem_insert_self _ _)))
      have hn : 0 ≤ ∑ z ∈ T, w z := Finset.sum_nonneg fun z _ => hw z
      rw [Finset.sum_insert hy, Finset.prod_insert hy]
      linarith only [hmul,mul_nonneg (hw y) hn]
  have bound (t : Finset ι) (sub : t ⊆ s) :
      (∏ i ∈ t, (1 - q i)) ≤ ∏ y ∈ t.biUnion A, (1 - w y) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      have hm := sub (Finset.mem_insert_self i t)
      have st : t ⊆ s := fun _ hz => sub (Finset.mem_insert_of_mem hz)
      have sa : A i ⊆ s.biUnion A := fun _ hy => Finset.mem_biUnion.mpr ⟨i,hm,hy⟩
      have su : A i ∪ t.biUnion A ⊆ s.biUnion A := by
        rw [← Finset.biUnion_insert]
        exact Finset.biUnion_subset_biUnion_of_subset_left A sub
      have row := (sub_le_sub_left (cap i hm) 1).trans (single (A i) sa)
      have pn : 0 ≤ ∏ j ∈ t, (1 - q j) :=
        Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hq j (st hj))
      have pa : 0 ≤ ∏ y ∈ A i, (1 - w y) :=
        Finset.prod_nonneg fun y hy => pos y (sa hy)
      rw [Finset.prod_insert hi, Finset.biUnion_insert]
      refine (mul_le_mul row (ih st) pn pa).trans ?_
      rw [← Finset.prod_union_inter]
      exact mul_le_of_le_one_right
        (Finset.prod_nonneg fun y hy => pos y (su hy))
        (Finset.prod_le_one (fun y hy => pos y (sa (Finset.mem_inter.mp hy).1))
          (fun y _ => sub_le_self _ (hw y)))
  exact bound s (Finset.Subset.refl _)
