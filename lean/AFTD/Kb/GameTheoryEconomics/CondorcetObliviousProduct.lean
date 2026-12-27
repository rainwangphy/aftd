import AFTD.Prelude

/-!
# condorcet_oblivious_product

Topic: social_choice   Node: 3c05cc84293b

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

For finite states of nonnegative real weights summing to one and nonnegative functions indexed by an arbitrary type, suppose any two states are ordered in the same weak direction for all the functions. On every finite index set the product of weighted means is at most the weighted mean of the product.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_product
    {I K : Type} [Fintype I] (p : I → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ps : ∑ x, p x = 1)
    (F : K → I → ℝ) (hf : ∀ k x, 0 ≤ F k x)
    (ord : ∀ x y, (∀ k, F k x ≤ F k y) ∨ (∀ k, F k y ≤ F k x))
    (s : Finset K) :
    (∏ k ∈ s, ∑ x, p x * F k x) ≤ ∑ x, p x * ∏ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ps]
  | @insert k s h ih =>
    let f := F k
    let g (x : I) := ∏ l ∈ s, F l x
    have mono {x y} (hxy : ∀ l, F l x ≤ F l y) : g x ≤ g y :=
      prod_le_prod (fun i _ => hf i x) (fun i _ => hxy i)
    have pair (x y : I) :
        f x * g y + f y * g x ≤ f x * g x + f y * g y := by
      rcases ord x y with a|a
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (show f x ≤ f y from a k))
          (sub_nonneg.mpr (mono a))]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (show f y ≤ f x from a k))
          (sub_nonneg.mpr (mono a))]
    let E (v : I → ℝ) := ∑ x, p x * v x
    let z := E (fun x => f x * g x)
    have first (y : I) : E f * g y + E g * f y ≤ z + f y * g y := by
      have a := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (pair x y) (hp x)
      simp only [mul_add, sum_add_distrib] at a
      have eq (x) : p x * (f y * g x) = p x * g x * f y := by ring
      have eq' (x) : p x * (f x * g y) = p x * f x * g y := (mul_assoc _ _ _).symm
      simp only [eq,eq',← sum_mul, ps, one_mul] at a
      exact a
    have second := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_left (first y) (hp y)
    have eq (y) : p y * (E f * g y + E g * f y) =
        p y * g y * E f + p y * f y * E g := by ring
    have eq' (y) : p y * (z + f y * g y) = p y * z + p y * (f y * g y) := mul_add _ _ _
    simp only [eq, eq', sum_add_distrib, ← sum_mul, ps, one_mul] at second
    have bound : E f * E g ≤ z := by
      unfold z E at second ⊢
      linarith only [second]
    simp only [prod_insert h]
    exact (mul_le_mul_of_nonneg_left ih
      (sum_nonneg fun x _ => mul_nonneg (hp x) (hf k x))).trans bound
