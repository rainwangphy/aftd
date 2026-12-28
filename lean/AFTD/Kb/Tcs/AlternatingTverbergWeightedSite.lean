import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergWeights
import AFTD.Kb.Tcs.AlternatingTverbergWeakSite
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_weighted_site

Topic: combinatorics   Node: cbb81ca24452

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Suppose weak affine tests with pointwise negative sum admit a nondecreasing assignment of n cyclic labels on at least d+1 homogeneous points. A row on which one deficit strictly exceeds the total positive part gives an insertion witness of length n.
-/

set_option maxHeartbeats 1600000

/-- Suppose weak affine tests with pointwise negative sum admit a nondecreasing assignment of n cyclic labels on at least d+1 homogeneous points. A row on which one deficit strictly exceeds the total positive part gives an insertion witness of length n. -/
theorem alternating_tverberg_weighted_site {d m n r : ℕ}
    (hm : d+1 ≤ m) (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (u : Fin n → Fin m) (hmono : Monotone u)
    (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
    (hf : ∀ y, (∑ i, (F i y - a i)) < 0)
    (hg : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → a i ≤ F i (p (u k)))
    (j : Fin m) (x : Fin r)
    (h : (∑ i, max (F i (p j) - a i) 0) < -(F x (p j) - a x)) :
    alternating_tverberg_insertion_witness d r n := by
  classical
  obtain ⟨w,hw,hw1,hx⟩ := alternating_tverberg_weights x (fun i => F i (p j) - a i) h
  let G (i) := F i - w i • (∑ l, F l)
  let b' (i) := a i - w i * (∑ l, a l)
  have val (i) (y) : G i y - b' i =
      (F i y - a i) - w i * (∑ l, (F l y - a l)) := by
    simp only [G,b',ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul,Finset.sum_sub_distrib]
    ring
  refine alternating_tverberg_weak_site hm p hp u hmono G b' ?_ ?_ j x ?_
  · intro y
    by_contra! hh
    haveI : Nonempty (Fin r) := ⟨x⟩
    have hpos : 0 < ∑ i, (G i y - b' i) :=
      Finset.sum_pos (fun i _ => sub_pos.mpr (hh i)) Finset.univ_nonempty
    simp_rw [val] at hpos
    rw [Finset.sum_sub_distrib (f := fun i => F i y - a i),← Finset.sum_mul,hw1,
      one_mul,sub_self] at hpos
    exact lt_irrefl _ hpos
  · intro k i hi
    rw [← sub_pos,val]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (hw i) (hf _)).trans_le (sub_nonneg.mpr (hg k i hi)))
  · intro i hi
    rw [← sub_pos,val]
    exact hx i hi
