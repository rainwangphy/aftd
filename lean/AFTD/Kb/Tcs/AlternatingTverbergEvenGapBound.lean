import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergEvenRemainder
import AFTD.Kb.Tcs.AlternatingTverbergTwoSidedGain
import AFTD.Kb.Tcs.AlternatingTverbergGapCover
import AFTD.Kb.Tcs.AlternatingTverbergCyclicMarks
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_even_gap_bound

Topic: combinatorics   Node: 501bd149deac

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Counting two-sided runs on a cycle of complete rounds.

Write the largest zero-tolerance failing length in positive even dimension as qr+s, 0≤s<r. For every natural k with ks<r−1 one has q(k+1)≤(r−1)d/2.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

/-- Write the largest zero-tolerance failing length in positive even dimension as qr+s, 0≤s<r. For every natural k with ks<r−1 one has q(k+1)≤(r−1)d/2. -/
theorem alternating_tverberg_even_gap_bound {d r : ℕ} (heven : Even d) (hd : 1 ≤ d)
    (hr : 2 ≤ r) :
    let F := alternating_tverberg_number d r 0 - 1
    ∀ k : ℕ, k * (F % r) < r-1 → F/r * (k+1) ≤ (r-1) * (d/2) := by
  classical
  intro F k hk
  let s := F%r
  let q := F/r
  let n := r*q
  have hr' : 0 < r := by omega
  have hs : s < r := Nat.mod_lt F hr'
  have hsum : s+n = F := Nat.mod_add_div F r
  change k*s < r-1 at hk
  change q*(k+1) ≤ _
  by_contra! gt
  have hpos : 1 ≤ s := by
    by_contra! h
    have le : q ≤ s*(d/2) := alternating_tverberg_even_remainder heven hd hr
    rw [show s = 0 by omega,zero_mul] at le
    rw [Nat.eq_zero_of_le_zero le,zero_mul] at gt
    omega
  have hb : k+1 ≤ r-1 := by
    have hh := Nat.mul_le_mul_left k hpos
    omega
  have hq : d/2 < q := by
    by_contra! h
    apply gt.not_ge
    rw [Nat.mul_comm q]
    exact Nat.mul_le_mul hb h
  have hn : d+1 ≤ n := by
    have le : 2*q ≤ n := Nat.mul_le_mul_right _ hr
    omega
  have dv : r ∣ n := dvd_mul_right r q
  have : NeZero r := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have e : n+s+1 = alternating_tverberg_number d r 0 := by unfold F at *; omega
  have bad : ¬ alternating_tverberg_tolerant d r 0 n := by
    intro ht
    have h : alternating_tverberg_number d r 0 ≤ n :=
      Nat.sInf_le (s := {m | alternating_tverberg_tolerant d r 0 m}) ht
    omega
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hr bad
  let P (j : Fin n) (i : Fin r) := b i < L i (p j)
  have pass (j : Fin n) : P j j.val :=
    hg j _ rfl (by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)])
  have block (j : Fin n) (u : ℕ) (hu : u ≤ s) :
      ∃ a : ℕ, a ≤ s ∧ ∃ i : Fin r, i + u = (j.val:Fin r) + a ∧ ¬P j i := by
    by_contra! h
    have hg' := alternating_tverberg_two_sided_gain heven hn dv p hp L b he pass j u hu h
    rw [e] at hg'
    exact hg' (alternating_tverberg_threshold_mem hr _)
  let S := Finset.univ.filter fun j : Fin n => ∃ a : ℕ, 0 < a ∧ a < r ∧ ¬P (j-a) j.val
  have mem (j : Fin n) : j ∈ S ↔ ∃ a : ℕ, 0 < a ∧ a < r ∧ ¬P (j-a) j.val := by simp [S]
  have low := alternating_tverberg_gap_cover hr dv hs hk P pass block S mem
  have high := alternating_tverberg_cyclic_marks hr dv heven p hp L b pass S mem
  have h := low.trans (Nat.mul_le_mul_left (r-1) high)
  change r*q*(k+1) ≤ _ at h
  rw [Nat.mul_assoc,Nat.mul_left_comm (r-1) r] at h
  exact gt.not_ge (Nat.le_of_mul_le_mul_left h hr')
