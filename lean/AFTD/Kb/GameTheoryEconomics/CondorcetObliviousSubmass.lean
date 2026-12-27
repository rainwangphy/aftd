import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousProduct
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousTangent

/-!
# condorcet_oblivious_submass

Topic: social_choice   Node: 4b6b7a50fbed

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

For a finite set of states, take nonnegative real weights of arbitrary total mass, four nonnegative real functions and positive t with 4t³=1. Suppose for each pair of states the four functions weakly order them all in the same direction. For some function its weighted sum is at most the weighted sum of the pointwise product of all four plus the constant 3t/4 inside the sum.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_submass
    {I : Type} [Fintype I] (t : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1)
    (p : I → ℝ) (hp : ∀ x, 0 ≤ p x)
    (F : Fin 4 → I → ℝ) (hf : ∀ k x, 0 ≤ F k x)
    (ord : ∀ x y, (∀ k, F k x ≤ F k y) ∨ (∀ k, F k y ≤ F k x)) :
    ∃ k, (∑ x, p x * F k x) ≤ ∑ x, p x * ((∏ j, F j x) + 3*t/4) := by
  let z := ∑ x, p x
  rcases (sum_nonneg (s:=univ) fun x _ => hp x).eq_or_lt with e|e
  · have hz : ∀ x, p x = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => hp i)).mp e.symm x (mem_univ _)
    exact ⟨0,by simp [hz]⟩
  have zp : 0 < z := e
  let q (x : I) := p x / z
  have qp (x : I) : 0 ≤ q x := div_nonneg (hp x) zp.le
  have qs : ∑ x, q x = 1 := by
    unfold q
    rw [← sum_div]
    exact div_self zp.ne'
  let a (k : Fin 4) := ∑ x, q x * F k x
  obtain ⟨k,_,hk⟩ := exists_min_image univ a univ_nonempty
  have np : 0 ≤ a k := sum_nonneg fun x _ => mul_nonneg (qp x) (hf k x)
  have lb : a k ^ 4 ≤ ∑ x, q x * ∏ j, F j x := by
    calc
      _ = ∏ _j : Fin 4, a k := by simp
      _ ≤ ∏ j, a j := prod_le_prod (fun _ _ => np) hk
      _ ≤ _ := condorcet_oblivious_product q qp qs F hf ord univ
  have u : (∑ x, q x * F k x) ≤ ∑ x, q x * ((∏ j, F j x) + 3*t/4) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,qs,one_mul]
    exact (condorcet_oblivious_tangent t _ ht hc np).trans (add_le_add_left lb _)
  refine ⟨k,?_⟩
  simp only [q,div_mul_eq_mul_div,← sum_div] at u
  exact (div_le_div_iff_of_pos_right zp).mp u
