import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.AlternatingTverbergTwoSidedGain
import AFTD.Kb.Tcs.AlternatingTverbergCyclicMarks
import AFTD.Kb.Tcs.AlternatingTverbergPeriodicMarks

/-!
# alternating_tverberg_mark_rigidity

Topic: combinatorics   Node: 51527909b0ca

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Testing equality in the cyclic variation argument by transferring a separating test.

In even dimension, equality in the forward mark count when s divides r−1 forces marks of every color at periodic positions. Every s consecutive labels contain exactly one mark.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- In even dimension, equality in the forward mark count when s divides r−1 forces marks of every color at periodic positions. Every s consecutive labels contain exactly one mark. -/
theorem alternating_tverberg_mark_rigidity {d n r s : ℕ} [NeZero n] [NeZero r]
    (heven : Even d) (hd : d+1 ≤ n) (hdv : r ∣ n)
    (hs : 0 < s) (hsr : s < r) (div : s ∣ r-1) (hn : n = s*(r*(d/2)))
    (ht : alternating_tverberg_tolerant d r 0 (n+s+1))
    (p : Fin n → Fin d → ℝ) (hp : is_order_type_homogeneous d n p)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (he : ∀ x, ∃ i, L i x ≤ b i)
    (hg : ∀ j : Fin n, b (j.val : Fin r) < L (j.val : Fin r) (p j)) :
    ∃ S : Finset (Fin n),
      (∀ j : Fin n, j ∈ S ↔ ∃ a : ℕ, 0 < a ∧ a < r ∧
        ¬(b j.val < L j.val (p (j - a)))) ∧
      (∀ j : Fin n, j ∈ S → ∀ t : ℕ, j + t ∈ S ↔ s ∣ t) ∧
      ∀ i : Fin r, ∃ j ∈ S, (j.val:Fin r) = i := by
  classical
  let S := Finset.univ.filter fun j : Fin n =>
    ∃ a : ℕ, 0 < a ∧ a < r ∧ ¬(b j.val < L j.val (p (j - a)))
  have mem (j : Fin n) : j ∈ S ↔ ∃ a : ℕ, 0 < a ∧ a < r ∧
      ¬(b j.val < L j.val (p (j - a))) := by simp [S]
  have col (j : Fin n) (a : ℕ) :
      (((j+a).val:ℕ):Fin r) = (j.val:Fin r) + a := by
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_mod_of_dvd _ hdv,← Nat.cast_add,Fin.val_natCast]
  have size : s*S.card ≤ n := by
    conv => rhs; rw [hn]
    exact Nat.mul_le_mul_left s (alternating_tverberg_cyclic_marks
      (by omega) hdv heven p hp L b hg S mem)
  have hit (j : Fin n) : ∃ a : ℕ, 0 < a ∧ a ≤ s ∧ j + a ∈ S := by
    by_contra! h
    apply alternating_tverberg_two_sided_gain heven hd hdv p hp L b he hg j 0
      (Nat.zero_le s) _ ht
    intro a ha i eq
    simp only [Nat.cast_zero,add_zero] at eq
    subst i
    by_cases hz : a = 0
    · simpa [hz] using hg j
    by_contra no
    apply h a (by omega) ha
    apply (mem _).mpr
    refine ⟨a,by omega,by omega,?_⟩
    rw [add_sub_cancel_right,col]
    exact no
  obtain ⟨_,period⟩ := alternating_tverberg_periodic_marks hs S size hit
  refine ⟨S,mem,period,fun i => ?_⟩
  obtain ⟨a,_,_,ha⟩ := hit 0
  let j := (0:Fin n) + a
  let w : Fin r := (j.val:Fin r)-i
  have h : s ∣ w.val*(r-1) := dvd_mul_of_dvd_right div _
  refine ⟨j+↑(w.val*(r-1)),(period j ha _).mpr h,?_⟩
  have eq : ((r-1:ℕ):Fin r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_one (R := Fin r),← Nat.cast_add,Nat.sub_add_cancel (by omega)]
    simp
  rw [col,Nat.cast_mul,Fin.cast_val_eq_self,eq,mul_neg_one]
  unfold w; abel
