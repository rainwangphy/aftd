import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePeriodShiftSum

/-!
# finite_period_count_error

Topic: graphs   Node: 448979fd7b4f

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Counts for unbounded disjoint families in the small-prime assignment.

For a predicate with positive integer period D, let C(n) count the successes in [0,n). Then |C(n)−nC(D)/D| ≤ D.
-/

theorem finite_period_count_error {D : ℕ} (hD : 0 < D)
    (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ i j : ℕ, i ≡ j [MOD D] → (P i ↔ P j)) (n : ℕ) :
    |(((Finset.range n).filter P).card : ℝ) -
      (n:ℝ)*(((Finset.range D).filter P).card : ℝ)/D| ≤ D := by
  let C := fun b : ℕ => ((Finset.range b).filter P).card
  let f := fun i : ℕ => if P i then (1:ℕ) else 0
  have eq (b : ℕ) : (∑ i ∈ Finset.range b, f i) = C b := by
    simp only [C,f,Finset.sum_boole,Nat.cast_id]
  have step (b : ℕ) : C (b+D) = C b + C D := by
    rw [← eq (b+D),Finset.sum_range_add,eq b]
    exact congrArg (C b + ·) (finite_period_shift_sum P hp b)
  have blocks (r l : ℕ) : C (r+l*D) = C r + l*C D := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,← add_assoc,step,ih,Nat.succ_mul,add_assoc]
  let r := n%D
  let l := n/D
  have decomp : n = r+l*D := by
    dsimp only [r,l]
    rw [mul_comm (n/D) D,Nat.mod_add_div]
  have count : C n = C r+l*C D := by
    exact (congrArg C decomp).trans (blocks r l)
  have hcount : (C n:ℝ) = (C r:ℝ)+(l:ℝ)*C D := by exact_mod_cast count
  have decomp' : (n:ℝ) = (r:ℝ)+(l:ℝ)*D := by exact_mod_cast decomp
  have dp : 0 < (D:ℝ) := by exact_mod_cast hD
  have part : (n:ℝ)*C D/D = (r:ℝ)*C D/D + (l:ℝ)*C D := by
    rw [decomp']
    field_simp
  have bound (b : ℕ) : (C b:ℝ) ≤ b := by
    have h : C b ≤ b := by simpa [C] using Finset.card_filter_le (Finset.range b) P
    exact_mod_cast h
  have small : (r:ℝ) ≤ D := by exact_mod_cast (Nat.mod_lt n hD).le
  have est : (r:ℝ)*C D/D ≤ D := (div_le_iff₀ dp).mpr
    (mul_le_mul small (bound D) (Nat.cast_nonneg _) dp.le)
  change |(C n:ℝ) - (n:ℝ)*C D/D| ≤ D
  rw [hcount,part]
  exact abs_le.mpr ⟨by linarith only [est,(Nat.cast_nonneg (C r) : (0:ℝ) ≤ C r)],
    by linarith only [(bound r).trans small,div_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg (C D))) dp.le]⟩
