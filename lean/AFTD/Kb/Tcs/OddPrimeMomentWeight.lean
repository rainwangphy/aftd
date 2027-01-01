import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeOddMultipleMoment

/-!
# odd_prime_moment_weight

Topic: graphs   Node: 872dffa7963d

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For a finite set Y of odd positive integers, a real A and a positive integer d, the sum of max(2A−y,0) over multiples of d in Y is at most A²/d.
-/

theorem odd_prime_moment_weight (Y : Finset ℕ) (hy : ∀ y ∈ Y, Odd y)
    (A : ℝ) (d : ℕ) (hd : 0 < d) :
    (∑ y ∈ Y.filter (fun y => d ∣ y), max (2*A-(y:ℝ)) 0) ≤ A^2/(d:ℝ) := by
  classical
  let X := Y.filter (fun y => d ∣ y)
  let Z := X.filter (fun y : ℕ => (y:ℝ) ≤ 2*A)
  have sz : (d:ℝ)*(Z.card:ℝ)^2 ≤ ∑ y ∈ Z, (y:ℝ) := by
    have hz : ∀ y ∈ Z, Odd y ∧ d ∣ y := by
      intro y h
      obtain ⟨h,hdv⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
      exact ⟨hy y h,hdv⟩
    have s := (Nat.cast_le (α:=ℝ)).mpr (odd_prime_odd_multiple_moment d hd Z hz)
    push_cast at s
    exact s
  calc
    _ = ∑ y ∈ Z, max (2*A-(y:ℝ)) 0 := by
      symm
      apply Finset.sum_subset (show Z ⊆ X from Finset.filter_subset _ _)
      intro y hy' hout
      have hn : ¬ (y:ℝ) ≤ 2*A := fun hl => hout (Finset.mem_filter.mpr ⟨hy',hl⟩)
      exact max_eq_right (sub_nonpos.mpr (lt_of_not_ge hn).le)
    _ = ∑ y ∈ Z, (2*A-(y:ℝ)) := by
      exact Finset.sum_congr rfl fun y hy' =>
        max_eq_left (sub_nonneg.mpr (Finset.mem_filter.mp hy').2)
    _ ≤ _ := by
      have hp : (0:ℝ) < d := by exact_mod_cast hd
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,le_div_iff₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_right sz hp.le,sq_nonneg (A-(d:ℝ)*Z.card)]
