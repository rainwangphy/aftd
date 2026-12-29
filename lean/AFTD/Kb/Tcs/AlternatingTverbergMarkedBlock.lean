import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergTwoSidedGain

/-!
# alternating_tverberg_marked_block

Topic: combinatorics   Node: 376169a29f9b

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

If a failure on whole rounds in even dimension cannot gain s+1 labels, a row passing its assigned and preceding s−1 colors under weak tests of negative total must strictly fail the next color.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- If a failure on whole rounds in even dimension cannot gain s+1 labels, a row passing its assigned and preceding s−1 colors under weak tests of negative total must strictly fail the next color. -/
theorem alternating_tverberg_marked_block {d n r s : ℕ} [NeZero n] [NeZero r]
    (heven : Even d) (hd : d+1 ≤ n) (hdv : r ∣ n) (hs : 0 < s)
    (ht : alternating_tverberg_tolerant d r 0 (n+s+1))
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hsum : ∀ x, ∑ i, (L i x - b i) < 0)
    (hg : ∀ j : Fin n, b (j.val : Fin r) ≤ L (j.val : Fin r) (p j))
    (j : Fin n)
    (hpre : ∀ a : ℕ, a < s → ∀ i : Fin r, i + a = (j.val:Fin r) → b i ≤ L i (p j)) :
    L ((j.val:Fin r) + 1) (p j) < b ((j.val:Fin r) + 1) := by
  classical
  let F (i) := L i - (r:ℝ)⁻¹ • ∑ l, L l
  let c (i) := b i - (r:ℝ)⁻¹ * ∑ l, b l
  have ev (i x) : F i x - c i = (L i x - b i) - (r:ℝ)⁻¹ * ∑ l, (L l x - b l) := by
    simp [F,c,Finset.sum_sub_distrib]
    ring
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  have pos (i x) (h : b i ≤ L i x) : c i < F i x := by
    rw [← sub_pos,ev]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (inv_pos.mpr hr) (hsum _)).trans_le
      (sub_nonneg.mpr h))
  have emp (x) : ∃ i, F i x ≤ c i := by
    by_contra! h
    have lt : 0 < ∑ i, (F i x - c i) :=
      Finset.sum_pos (fun i _ => sub_pos.mpr (h i)) Finset.univ_nonempty
    simp_rw [ev] at lt
    rw [Finset.sum_sub_distrib (f := fun i => L i x - b i),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ hr.ne',one_mul,sub_self] at lt
    exact lt_irrefl _ lt
  by_contra! h
  apply alternating_tverberg_two_sided_gain heven hd hdv p hp F c emp
    (fun j => pos _ _ (hg j)) j (s-1) (by omega) _ ht
  intro a ha i hi
  apply pos
  by_cases e : a = s
  · subst a
    have eq : i = (j.val:Fin r)+1 := by
      have h' : (s:Fin r) = 1+↑(s-1) := by rw [← Nat.cast_one (R := Fin r),← Nat.cast_add,Nat.add_sub_cancel' hs]
      rw [h',← add_assoc] at hi
      exact add_right_cancel hi
    rwa [eq]
  apply hpre (s-1-a) (by omega) i
  suffices i + ↑(s-1-a) + (a:Fin r) = j.val + (a:Fin r) from add_right_cancel this
  rw [add_assoc,← Nat.cast_add,Nat.sub_add_cancel (by omega)]
  exact hi
