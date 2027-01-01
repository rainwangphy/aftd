import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeCofactorSpan
import AFTD.Kb.Tcs.FiniteUnionComplementProduct

/-!
# odd_prime_hazard_union

Topic: graphs   Node: ac574ec1de0e

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let R ≥ 0 be real. In a finite indexed family of finite sets A(i) of odd natural numbers at most R, suppose the sum of 2/(R+y) over y in A(i) is at most q(i) ≤ 1 for each i. Then the union has size at most R·(1−∏ᵢ(1−q(i))).
-/

theorem odd_prime_hazard_union {ι : Type*} {R : ℝ} (hR : 0 ≤ R)
    (s : Finset ι) (A : ι → Finset ℕ) (q : ι → ℝ)
    (rangeA : ∀ i ∈ s, ∀ y ∈ A i, Odd y ∧ (y:ℝ) ≤ R)
    (hq : ∀ i ∈ s, q i ≤ 1)
    (cap : ∀ i ∈ s, (∑ y ∈ A i, 2 / (R + y)) ≤ q i) :
    ((s.biUnion A).card:ℝ) ≤ R * (1 - ∏ i ∈ s, (1 - q i)) := by
  let w (y : ℕ) := 2 / (R + y)
  have estimate (Y : Finset ℕ) (hY : ∀ y ∈ Y, Odd y ∧ (y:ℝ) ≤ R) :
      (Y.card:ℝ) ≤ R * (1 - ∏ y ∈ Y, (1 - w y)) := by
    induction Y using Finset.induction_on_min with
    | empty => simp
    | insert y Y first ih =>
      have hn : y ∉ Y := fun hy => (first y hy).false
      have hy := hY y (Finset.mem_insert_self _ _)
      have rest (z : ℕ) (hz : z ∈ Y) := hY z (Finset.mem_insert_of_mem hz)
      have gap (z : ℕ) (hz : z ∈ Y) : (y:ℝ)+2 ≤ z := by
        have odd_y := Nat.odd_iff.mp hy.1
        have odd_z := Nat.odd_iff.mp (rest z hz).1
        have lt := first z hz
        exact_mod_cast (show y + 2 ≤ z by omega)
      have count := odd_prime_cofactor_span (R:=R) (t:=1) Y
        (fun z hz => ⟨(rest z hz).1,one_dvd _,(rest z hz).2⟩)
        ((y:ℝ)+2) (by push_cast; linarith only [hy.2]) gap
      rw [Nat.cast_one] at count
      have py : (1:ℝ) ≤ y := by
        have odd_y := Nat.odd_iff.mp hy.1
        exact_mod_cast (show 1 ≤ y by omega)
      have den : 0 < R + (y:ℝ) := by linarith
      have left : 0 ≤ 1 - w y :=
        sub_nonneg.mpr ((div_le_iff₀ den).mpr (by linarith only [py,hy.2]))
      have right : 1 ≤ (R - Y.card) * w y := by
        rw [show w y = 2/(R+y) by rfl, ← mul_div_assoc]
        exact (le_div_iff₀ den).mpr (by linarith only [count])
      have step := mul_le_mul_of_nonneg_left (ih rest) left
      rw [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one, Finset.prod_insert hn]
      linarith only [right,step]
  have cover := finite_union_complement_product s A w q (by intro y; dsimp [w]; positivity) hq cap
  have ok (y : ℕ) (hy : y ∈ s.biUnion A) : Odd y ∧ (y:ℝ) ≤ R := by
    obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hy
    exact rangeA i hi y hy
  exact (estimate _ ok).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left cover 1) hR)
