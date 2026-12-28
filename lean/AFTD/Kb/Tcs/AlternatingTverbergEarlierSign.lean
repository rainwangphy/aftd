import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergAssignment
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_earlier_sign

Topic: combinatorics   Node: 89fb9021646c

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For a separated assignment minimizing the sum of row indices and any weak separator with pointwise negative total, a label that could move to an earlier row without breaking order has test value at that row at most the entire negative total.
-/

set_option maxHeartbeats 2800000

/-- For a separated assignment minimizing the sum of row indices and any weak separator with pointwise negative total, a label that could move to an earlier row without breaking order has test value at that row at most the entire negative total. -/
theorem alternating_tverberg_earlier_sign {d r n m : ℕ}
    (p : Fin m → Fin d → ℝ) (a : Fin n → Fin m)
    (ha : alternating_tverberg_assignment r p a)
    (hmin : ∀ a' : Fin n → Fin m, alternating_tverberg_assignment r p a' →
      (∑ j, (a j).val) ≤ ∑ j, (a' j).val)
    (F : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hf : ∀ x, (∑ i, (F i x - b i)) < 0)
    (hg : ∀ (k : Fin n) (i : Fin r), k.val % r = i.val → b i ≤ F i (p (a k)))
    (k : Fin n) (i : Fin r) (hi : k.val % r = i.val)
    (s : Fin m) (hs : s < a k) (hb : ∀ l, l < k → a l ≤ s) :
    F i (p s) - b i ≤ ∑ j, (F j (p s) - b j) := by
  classical
  let a' (l) := if l=k then s else a l
  have hmono : Monotone a' := by
    intro l j h
    unfold a'
    split_ifs with hl hj hj
    · exact le_rfl
    · subst l
      exact hs.le.trans (ha.1 h)
    · subst j
      exact hb _ (lt_of_le_of_ne h hl)
    · exact ha.1 h
  have smaller : (∑ j, (a' j).val) < ∑ j, (a j).val := by
    apply Finset.sum_lt_sum
    · intro j _
      unfold a'
      split
      · subst j
        exact hs.le
      · exact le_rfl
    · exact ⟨k,Finset.mem_univ _,by simpa [a'] using (show s.val < (a k).val from hs)⟩
  by_contra! h
  let T := -(∑ j, (F j (p s) - b j))
  have ht : 0 < T := neg_pos.mpr (hf (p s))
  have hr : 0 < (r:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  let u := min 1 ((F i (p s) - b i + T)/T)/2
  have hu : 0 < u := half_pos (lt_min one_pos (div_pos (by unfold T; linarith) ht))
  have hu1 : u < 1 := by unfold u; linarith [min_le_left (1:ℝ) ((F i (p s)-b i+T)/T)]
  have hu2 : u*T < F i (p s)-b i+T := by
    apply (lt_div_iff₀ ht).mp
    have hle : 2*u ≤ (F i (p s)-b i+T)/T := by
      unfold u
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      exact min_le_right _ _
    linarith
  let w (l : Fin r) := u/(r:ℝ) + if l=i then 1-u else 0
  have hw (l) : 0 < w l := by
    apply add_pos_of_pos_of_nonneg (div_pos hu hr)
    split <;> linarith
  have hw1 : ∑ l, w l = 1 := by
    simp only [w,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [mul_div_cancel₀ _ hr.ne']
    ring
  let G (l) := F l - w l • (∑ j, F j)
  let c (l) := b l - w l * (∑ j, b j)
  have val (l) (x) : G l x - c l =
      (F l x - b l) - w l * (∑ j, (F j x - b j)) := by
    simp only [G,c,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply,smul_eq_mul,Finset.sum_sub_distrib]
    ring
  apply smaller.not_ge
  apply hmin a'
  refine ⟨hmono,G,c,?_,?_⟩
  · intro x
    by_contra! h'
    have hpos : 0 < ∑ l, (G l x - c l) :=
      Finset.sum_pos (fun l _ => sub_pos.mpr (h' l)) ⟨i,Finset.mem_univ _⟩
    simp_rw [val] at hpos
    rw [Finset.sum_sub_distrib (f := fun l => F l x - b l),← Finset.sum_mul,hw1,
      one_mul,sub_self] at hpos
    exact lt_irrefl _ hpos
  · intro j l hj
    rw [← sub_pos,val]
    by_cases h' : j=k
    · subst j
      have : l=i := Fin.ext (hj.symm.trans hi)
      subst l
      rw [show a' k = s by simp [a'],show ∑ j, (F j (p s) - b j) = -T from (neg_neg _).symm,
        show w i = u/(r:ℝ)+(1-u) from by simp [w]]
      linarith [mul_pos (div_pos hu hr) ht]
    · rw [show a' j = a j from if_neg h']
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (hw l) (hf _)).trans_le
        (sub_nonneg.mpr (hg j l hj)))
