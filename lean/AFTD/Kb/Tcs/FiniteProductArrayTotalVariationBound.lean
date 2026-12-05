import AFTD.Prelude

/-!
# finite_product_array_total_variation_bound

Topic: online_algorithms   Node: 8d444b1e8e9e

Provenance: helper lemma. Helper for the arbitrary-order quadrature argument for OP-3053, derived here.

The sum of absolute differences of two finite product arrays is bounded by the sum over coordinates of the coordinatewise absolute difference times the product of the other coordinatewise maximum absolute row sums.
-/

open Finset

private theorem finite_product_coordinate_perturbation {I : Type*} [DecidableEq I]
    (s : Finset I) (f g h : I → ℝ) (hf : ∀ i ∈ s, |f i| ≤ h i)
    (hg : ∀ i ∈ s, |g i| ≤ h i) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
      ∑ i ∈ s, |f i-g i| * ∏ j ∈ s.erase i, h j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have fA := hf a (mem_insert_self ..)
    have gA := hg a (mem_insert_self ..)
    have fS (i) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    have gS (i) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
    have inst := ih fS gS
    have p : |∏ j ∈ s, g j| ≤ ∏ j ∈ s, h j := by
      rw [Finset.abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _) gS
    have split (i) (hi : i ∈ s) :
        |f i-g i| * (∏ j ∈ (insert a s).erase i, h j) =
        h a * (|f i-g i| * ∏ j ∈ s.erase i, h j) := by
      have ne : a ≠ i := fun eq => ha (eq.symm ▸ hi)
      rw [erase_insert_of_ne ne, prod_insert (by simp [ha])]
      ring
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha,sum_congr rfl split,← mul_sum]
    calc
      _ = |(f a-g a)*(∏ i ∈ s, g i) + f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)| := by
        congr 1; ring
      _ ≤ |(f a-g a)*(∏ i ∈ s, g i)| + |f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left p (abs_nonneg _))
          (mul_le_mul fA inst (abs_nonneg _) ((abs_nonneg _).trans fA))

theorem finite_product_array_total_variation_bound {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (p q : I → J → ℝ) :
    (∑ x : I → J, |(∏ i, p i (x i)) - ∏ i, q i (x i)|) ≤
      ∑ i, (∑ u, |p i u-q i u|) * ∏ j ∈ univ.erase i, ∑ u, max |p j u| |q j u| := by
  classical
  let H (i : I) (u : J) := max |p i u| |q i u|
  have each (x : I → J) := finite_product_coordinate_perturbation univ
    (fun i => p i (x i)) (fun i => q i (x i)) (fun i => H i (x i))
    (fun _ _ => le_max_left ..) (fun _ _ => le_max_right ..)
  apply (sum_le_sum (s := univ) (fun x _ => each x)).trans_eq
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let F (j : I) (u : J) := if j=i then |p i u-q i u| else H j u
  have row (x : I → J) : |p i (x i)-q i (x i)| * (∏ j ∈ univ.erase i, H j (x j)) =
      ∏ j, F j (x j) := by
    rw [← mul_prod_erase univ _ (mem_univ i)]
    simp only [F,if_pos rfl]
    congr 1
    apply prod_congr rfl
    intro j hj; exact (if_neg (ne_of_mem_erase hj)).symm
  simp only [row]
  rw [← Fintype.prod_sum,← mul_prod_erase univ _ (mem_univ i)]
  simp only [F,if_pos rfl]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [ne_of_mem_erase hj,H]
