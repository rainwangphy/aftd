import AFTD.Prelude

/-!
# finite_independent_discount_gap

Topic: graphs   Node: c2477028157b

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

On a finite index set Γ let real x,y satisfy 0 ≤ x ≤ y pointwise and ∑y ≤ 1/2. For any index P, the product of the factors 1−x exceeds or equals the product of the factors 1−y plus (y(P)−x(P))/2.
-/

theorem finite_independent_discount_gap {ι : Type} [DecidableEq ι] (Γ : Finset ι)
    (x y : ι → ℝ) (bound : ∀ p ∈ Γ, 0 ≤ x p ∧ x p ≤ y p)
    (mass : (∑ p ∈ Γ, y p) ≤ 1/2) (P : ι) (hp : P ∈ Γ) :
    (∏ p ∈ Γ, (1-y p)) + (y P-x P)/2 ≤ ∏ p ∈ Γ, (1-x p) := by
  have nonneg (p : ι) (h : p ∈ Γ) : 0 ≤ y p := (bound p h).1.trans (bound p h).2
  have bar (p : ι) (h : p ∈ Γ) : 0 ≤ 1-y p :=
    sub_nonneg.mpr ((Finset.single_le_sum nonneg h).trans (mass.trans (by norm_num)))
  have aux (T : Finset ι) (sub : T ⊆ Γ) : 1-(∑ p ∈ T,y p) ≤ ∏ p ∈ T,(1-y p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T h ih =>
      have hg := sub (Finset.mem_insert_self p T)
      have st : T ⊆ Γ := fun q hq => sub (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert h, Finset.sum_insert h]
      linarith only [mul_nonneg (nonneg p hg) (Finset.sum_nonneg
        (s:=T) (f:=y) (fun q hq => nonneg q (st hq))),
        mul_le_mul_of_nonneg_left (ih st) (bar _ hg)]
  have low : 1/2 ≤ ∏ p ∈ Γ.erase P, (1-y p) := by
    refine le_trans ?_ (aux _ (Finset.erase_subset _ _))
    have h := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset P Γ)
      (fun q hq _ => nonneg q hq)).trans mass
    linarith only [h]
  have inc : (∏ p ∈ Γ.erase P, (1-y p)) ≤ ∏ p ∈ Γ.erase P, (1-x p) :=
    Finset.prod_le_prod (fun q hq => bar q (Finset.mem_of_mem_erase hq))
      (fun q hq => sub_le_sub_left (bound q (Finset.mem_of_mem_erase hq)).2 _)
  rw [← Γ.prod_erase_mul (fun p => 1-y p) hp,← Γ.prod_erase_mul (fun p => 1-x p) hp]
  have z := mul_le_mul_of_nonneg_right inc
    (sub_nonneg.mpr ((bound P hp).2.trans (sub_nonneg.mp (bar P hp))))
  linarith only [z,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr (bound P hp).2)]
