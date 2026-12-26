import AFTD.Prelude

/-!
# monic_recurrence_moment_gap_sign

Topic: combinatorics   Node: 3de82d66a91c

Provenance: helper lemma. OP-4040, IN-2720. Ordinary spherical design LP as in arXiv:2612.00830 in the approach to the unequal-radius problem extending arXiv:2612.17520. Compare the classical nonnegative linearization criterion in https://math.uni.wroc.pl/~szwarc/ps/linear.pdf#page=2 and the low band in op4040_optimizer_low_band.

Take a real monic three-term recurrence with nonnegative nondecreasing weights starting at zero and bounded by one. For the expansion through m with nonpositive coefficients from n on, a linear functional annihilating lower modes and the opposite parity through m+j and nonnegative on the upper modes through m+j forces the coefficient at n−j to be nonnegative, provided 1≤j≤n, n−j≤m, its nth moment is strictly positive and its next moments below n+j vanish. The required comparison is that it takes nonnegative values on the expansion multiplied by any function attaining a maximum at two on the interval [−2,2].
-/

/-!
Monic multiplication in a tridiagonal basis.

For a recurrence x P_b = P_{b+1} + v_b P_{b-1}, the input is the column
index b and the output is the row index a. The coefficient of P_a in
x^j P_b is walk v j a b. Only finite sums are used.

The main existence result is exists_test. The product formula is
mix_product. For the spherical application use x = 2t, v_0 = 0 and
v_i = 4 A_{i-1} B_i for i > 0, with the monic basis in the variable x.
-/

namespace DesignWalk
noncomputable section
open Finset

set_option maxHeartbeats 1400000

/-- Powers of the matrix, by right multiplication. -/
def walk (v : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => if a = b then 1 else 0
  | j+1, a, b => walk v j a (b+1) + v b * walk v j a (b-1)

lemma walk_succ (v : ℕ → ℝ) (j a b : ℕ) :
    walk v (j+1) a b = walk v j a (b+1) + v b * walk v j a (b-1) := by
  rw [walk]

/-- Left multiplication at any strictly positive output index. -/
lemma walk_left (v : ℕ → ℝ) (j a b : ℕ) :
    walk v (j+1) (a+1) b =
      walk v j a b + v (a+2) * walk v j (a+2) b := by
  induction j generalizing b with
  | zero =>
    cases b with
    | zero => simp [walk]
    | succ b =>
      by_cases h : a+1 = b
      · subst b
        simp [walk,show a ≠ a+1+1 by omega]
      · simp [walk, h]
  | succ j ih =>
    rw [walk_succ v (j+1), ih (b+1), ih (b-1), walk_succ v j a b,
      walk_succ v j (a+2) b]
    ring

lemma walk_out (v : ℕ → ℝ) (j a b : ℕ) (h : b + j < a) :
    walk v j a b = 0 := by
  induction j generalizing b with
  | zero => rw [walk, if_neg (show a ≠ b by omega)]
  | succ j ih =>
    rw [walk, ih (b+1) (by omega), ih (b-1) (by omega), mul_zero, add_zero]

lemma walk_top (v : ℕ → ℝ) (j a b : ℕ) (h : a = b + j) :
    walk v j a b = 1 := by
  induction j generalizing b with
  | zero => rw [walk, if_pos (show a = b by omega)]
  | succ j ih =>
    rw [walk, ih (b+1) (by omega), walk_out v j a (b-1) (by omega),
      mul_zero, add_zero]

lemma walk_parity (v : ℕ → ℝ) (h0 : v 0 = 0) (j a b : ℕ)
    (h : (a+b)%2 ≠ j%2) : walk v j a b = 0 := by
  induction j generalizing b with
  | zero => rw [walk, if_neg (show a ≠ b by omega)]
  | succ j ih =>
    rw [walk, ih (b+1) (by omega)]
    by_cases hb : b = 0
    · rw [hb, h0, zero_mul, add_zero]
    · rw [ih (b-1) (by omega), mul_zero, add_zero]

/-- Reversing a path multiplies its weight by this factor. The argument
does not require strict positivity of v, or division by a product. -/
def weight (v : ℕ → ℝ) (a : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => weight v a k * v (a+k+1)

lemma weight_succ (v : ℕ → ℝ) (a k : ℕ) :
    weight v a (k+1) = weight v a k * v (a+k+1) := by
  rw [weight]

lemma weight_nonneg (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (a k : ℕ) :
    0 ≤ weight v a k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight]
    exact mul_nonneg ih (hv _)

lemma walk_reverse (v : ℕ → ℝ) (j a k : ℕ) :
    walk v j a (a+k) = weight v a k * walk v j (a+k) a := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp [walk, weight]
    | succ k =>
      simp only [walk, if_neg (show a ≠ a+(k+1) by omega),
        if_neg (show a+(k+1) ≠ a by omega), mul_zero]
  | succ j ih =>
    cases k with
    | zero => simp [weight]
    | succ k =>
      change walk v (j+1) a (a+k+1) =
        weight v a (k+1) * walk v (j+1) (a+k+1) a
      rw [walk_succ v j a (a+k+1), walk_left v j (a+k) a,
        show a+k+1-1 = a+k by omega]
      have h : walk v j a (a+k+1+1) =
          weight v a (k+1+1) * walk v j (a+k+1+1) a := ih (k+1+1)
      rw [h, ih k, weight_succ v a (k+1), weight_succ v a k]
      ring

/-- A finite combination of powers. The cutoff j is included. -/
def mix (v c : ℕ → ℝ) (j a b : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), c i * walk v i a b

def test (c : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (j+1), c i * x^i

lemma mix_reverse (v c : ℕ → ℝ) (j a k : ℕ) :
    mix v c j a (a+k) = weight v a k * mix v c j (a+k) a := by
  unfold mix
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [walk_reverse v i a k]
  ring

lemma mix_comm (v c : ℕ → ℝ) (j a b : ℕ) :
    mix v c j (a+1) (b+1) + v b * mix v c j (a+1) (b-1) =
      mix v c j a b + v (a+2) * mix v c j (a+2) b := by
  unfold mix
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := walk_left v i a b
  rw [walk_succ v i (a+1) b] at h
  linear_combination (c i) * h

lemma mix_out (v c : ℕ → ℝ) (j a b : ℕ) (h : b+j < a) :
    mix v c j a b = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [walk_out v i a b (by omega), mul_zero]

lemma mix_top (v c : ℕ → ℝ) (j a b : ℕ) (h : a = b+j) :
    mix v c j a b = c j := by
  unfold mix
  rw [sum_range_succ, walk_top v j a b h, mul_one]
  have hz : (∑ i ∈ range j, c i * walk v i a b) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [walk_out v i a b (by omega), mul_zero]
  rw [hz, zero_add]

lemma mix_parity (v c : ℕ → ℝ) (h0 : v 0 = 0) (j : ℕ)
    (hc : ∀ i, i%2 ≠ j%2 → c i = 0)
    (a b : ℕ) (h : (a+b)%2 ≠ j%2) : mix v c j a b = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i%2 = j%2
  · rw [walk_parity v h0 i a b (by omega), mul_zero]
  · rw [hc i hi, zero_mul]

/-- Eliminate, in decreasing order, the entries in row n to the right
of the leading entry and up to the main diagonal. The parameter r counts
the completed eliminations. -/
lemma eliminate (v : ℕ → ℝ) (h0 : v 0 = 0) (n j : ℕ) (hj : j ≤ n)
    (r : ℕ) (hr : r ≤ j) :
    ∃ c : ℕ → ℝ, c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      (∀ i, i%2 ≠ j%2 → c i = 0) ∧
      ∀ s, j-r ≤ s → s < j → mix v c j n (n-s) = 0 := by
  induction r with
  | zero =>
    refine ⟨fun i => if i = j then 1 else 0, if_pos rfl,
      fun i hi => if_neg (by omega), fun i hi => if_neg (by omega), ?_⟩
    intro s hs hsj
    omega
  | succ r ih =>
    obtain ⟨c, cm, cd, cp, ce⟩ := ih (by omega)
    let s := j-(r+1)
    have sl : s < j := by dsimp [s]; omega
    have sn : s ≤ n := by omega
    let u := mix v c j n (n-s)
    let e := fun i : ℕ => c i - (if i = s then u else 0)
    have diff (a b : ℕ) : mix v e j a b = mix v c j a b - u * walk v s a b := by
      have mem : s ∈ range (j+1) := mem_range.mpr (by omega)
      simp only [mix, e, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
        sum_ite_eq', if_pos mem]
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · simp [e, cm, sl.ne']
    · intro i hi
      simp [e, cd i hi, show i ≠ s by omega]
    · intro i hi
      by_cases eq : i = s
      · subst i
        have hu : u = 0 := mix_parity v c h0 j cp n (n-s) (by omega)
        simp [e, hu, cp s hi]
      · simp [e, eq, cp i hi]
    · intro t ht htj
      change s ≤ t at ht
      rw [diff]
      rcases eq_or_lt_of_le ht with eq | lt
      · subst t
        rw [walk_top v s n (n-s) (by omega), mul_one]
        exact sub_self _
      · have prev : j-r ≤ t := by dsimp [s] at lt; omega
        rw [ce t prev htj, walk_out v s n (n-t) (by omega), mul_zero, sub_zero]

/-- In a band of diagonals just below the main diagonal, nonnegative
initial entries in row n propagate along every diagonal. Commutation
is used to enlarge this band by one offset at each induction step. -/
lemma propagate (v : ℕ → ℝ) (h0 : v 0 = 0) (hv : ∀ i, 0 ≤ v i)
    (mono : Monotone v) (n j : ℕ) (hj : j ≤ n) (M : ℕ → ℕ → ℝ)
    (outside : ∀ a b, b+j < a → M a b = 0)
    (row : ∀ b, b ≤ n → 0 ≤ M n b)
    (comm : ∀ a b, M (a+1) (b+1) + v b * M (a+1) (b-1) =
      M a b + v (a+2) * M (a+2) b) :
    ∀ a b, n ≤ a → b ≤ a →
      0 ≤ M a b ∧ M a b ≤ M (a+1) (b+1) := by
  have step (r : ℕ) : ∀ a b, n ≤ a → b ≤ a → b+j < a+r →
      0 ≤ M a b ∧ M a b ≤ M (a+1) (b+1) := by
    induction r with
    | zero =>
      intro a b ha hb h
      rw [outside a b (by omega), outside (a+1) (b+1) (by omega)]
      exact ⟨le_rfl, le_rfl⟩
    | succ r ih =>
      have inc (a b : ℕ) (ha : n ≤ a) (hb : b ≤ a) (h : b+j < a+(r+1)) :
          M a b ≤ M (a+1) (b+1) := by
        have pos := (ih (a+2) b (by omega) (by omega) (by omega)).1
        have cmp : v b * M (a+1) (b-1) ≤ v (a+2) * M (a+2) b := by
          by_cases bz : b = 0
          · rw [bz, h0, zero_mul]
            subst b
            exact mul_nonneg (hv _) pos
          have old := (ih (a+1) (b-1) (by omega) (by omega) (by omega)).2
          rw [show b-1+1 = b by omega] at old
          exact (mul_le_mul_of_nonneg_left old (hv b)).trans
            (mul_le_mul_of_nonneg_right (mono (by omega : b ≤ a+2)) pos)
        linarith only [comm a b, cmp]
      intro a
      induction a with
      | zero =>
        intro b ha hb h
        have nz : n = 0 := by omega
        refine ⟨?_, inc 0 b ha hb h⟩
        rw [← nz]
        exact row b (by omega)
      | succ a ia =>
        intro b ha hb h
        refine ⟨?_, inc (a+1) b ha hb h⟩
        rcases eq_or_lt_of_le ha with eq | lt
        · rw [← eq]
          exact row b (by omega)
        cases b with
        | zero =>
          exact (outside (a+1) 0 (by omega)).ge
        | succ b =>
          have prev := ia b (by omega) (by omega) (by omega)
          exact prev.1.trans prev.2
  intro a b ha hb
  exact step (j+1) a b ha hb (by omega)

/-- A monic parity test for any order j ≤ n. The leading entry in row n
is at column n-j. Every row from n onward is nonnegative, including
the part strictly above the main diagonal. -/
theorem exists_test (v : ℕ → ℝ) (h0 : v 0 = 0) (hv : ∀ i, 0 ≤ v i)
    (mono : Monotone v) (n j : ℕ) (hj : j ≤ n) :
    ∃ c : ℕ → ℝ, c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      (∀ i, i%2 ≠ j%2 → c i = 0) ∧
      (∀ b, b ≤ n → mix v c j n b = if b+j = n then 1 else 0) ∧
      (∀ a b, n ≤ a → 0 ≤ mix v c j a b) ∧
      ∀ a b, n ≤ a → b ≤ a → mix v c j a b ≤ mix v c j (a+1) (b+1) := by
  obtain ⟨c, cm, cd, cp, ce⟩ := eliminate v h0 n j hj j le_rfl
  have base (b : ℕ) (hb : b ≤ n) :
      mix v c j n b = if b+j = n then 1 else 0 := by
    split
    · rename_i he
      rw [mix_top v c j n b he.symm, cm]
    · rename_i he
      rcases lt_or_gt_of_ne he with lt | gt
      · exact mix_out v c j n b lt
      have z := ce (n-b) (by omega) (by omega)
      rw [show n-(n-b) = b by omega] at z
      exact z
  have row (b : ℕ) (hb : b ≤ n) : 0 ≤ mix v c j n b := by
    rw [base b hb]
    split <;> norm_num
  have lower := propagate v h0 hv mono n j hj (mix v c j)
    (mix_out v c j) row (mix_comm v c j)
  refine ⟨c, cm, cd, cp, base, ?_, fun a b ha hb => (lower a b ha hb).2⟩
  intro a b ha
  rcases le_total b a with hb | hb
  · exact (lower a b ha hb).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [mix_reverse]
  exact mul_nonneg (weight_nonneg v hv a k) (lower (a+k) a (by omega) (by omega)).1

/-- A basis satisfying the three-term recurrence evaluates each column
of a power as multiplication by the corresponding power of x. -/
lemma walk_product (v P : ℕ → ℝ) (x : ℝ)
    (recP : ∀ b, P (b+1) + v b * P (b-1) = x * P b)
    (j b N : ℕ) (h : b+j < N) :
    (∑ a ∈ range N, walk v j a b * P a) = x^j * P b := by
  induction j generalizing b with
  | zero =>
    have hb : b ∈ range N := mem_range.mpr (by omega)
    simp only [walk, ite_mul, one_mul, zero_mul, sum_ite_eq', if_pos hb, pow_zero]
  | succ j ih =>
    simp only [walk_succ v j, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    rw [ih (b+1) (by omega), ih (b-1) (by omega)]
    calc
      _ = x^j * (P (b+1) + v b * P (b-1)) := by ring
      _ = _ := by rw [recP b, pow_succ]; ring

/-- Product interface with any finite cutoff N above b+j. -/
theorem mix_product (v c P : ℕ → ℝ) (x : ℝ)
    (recP : ∀ b, P (b+1) + v b * P (b-1) = x * P b)
    (j b N : ℕ) (h : b+j < N) :
    (∑ a ∈ range N, mix v c j a b * P a) = test c j x * P b := by
  unfold mix test
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← mul_sum, walk_product v P x recP i b N (by omega)]

end
end DesignWalk
/- The endpoint bound.

A walk starting at b and taking at most j steps visits no index above
b+j. Modify v only above n+j by taking v_i=1 there. This leaves the
conditions in row n unchanged. Far enough out, cosine waves then satisfy
the recurrence on the whole interval visited from b. This gives the
endpoint estimate without a limit of matrix entries.
-/

namespace DesignWalk
noncomputable section
open Finset

set_option maxHeartbeats 1400000

lemma walk_local (v u : ℕ → ℝ) (L : ℕ) (hu : ∀ i, i ≤ L → u i = v i)
    (j a b : ℕ) (h : b+j ≤ L) : walk u j a b = walk v j a b := by
  induction j generalizing b with
  | zero => simp only [walk]
  | succ j ih =>
    rw [walk_succ u, walk_succ v, hu b (by omega),
      ih (b+1) (by omega), ih (b-1) (by omega)]

lemma mix_local (v u c : ℕ → ℝ) (L : ℕ) (hu : ∀ i, i ≤ L → u i = v i)
    (j a b : ℕ) (h : b+j ≤ L) : mix u c j a b = mix v c j a b := by
  unfold mix
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [walk_local v u L hu i a b (by omega)]

lemma walk_far_product (v P : ℕ → ℝ) (x : ℝ) (L : ℕ)
    (recP : ∀ i, L < i → P (i+1) + v i * P (i-1) = x * P i)
    (j b N : ℕ) (h : b+j < N) (far : L+j < b) :
    (∑ a ∈ range N, walk v j a b * P a) = x^j * P b := by
  induction j generalizing b with
  | zero =>
    have hb : b ∈ range N := mem_range.mpr (by omega)
    simp only [walk, ite_mul, one_mul, zero_mul, sum_ite_eq', if_pos hb, pow_zero]
  | succ j ih =>
    simp only [walk_succ v j, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    rw [ih (b+1) (by omega) (by omega), ih (b-1) (by omega) (by omega)]
    calc
      _ = x^j * (P (b+1) + v b * P (b-1)) := by ring
      _ = _ := by rw [recP b (by omega), pow_succ]; ring

lemma mix_far_product (v c P : ℕ → ℝ) (x : ℝ) (L : ℕ)
    (recP : ∀ i, L < i → P (i+1) + v i * P (i-1) = x * P i)
    (j b N : ℕ) (h : b+j < N) (far : L+j < b) :
    (∑ a ∈ range N, mix v c j a b * P a) = test c j x * P b := by
  unfold mix test
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [← mul_sum, walk_far_product v P x L recP i b N (by omega) (by omega)]

lemma cosine_eval (v c : ℕ → ℝ) (L : ℕ) (hu : ∀ i, L < i → v i = 1)
    (j b N : ℕ) (h : b+j < N) (far : L+j < b) (θ : ℝ) :
    (∑ a ∈ range N, mix v c j a b * Real.cos (((a : ℝ) - b) * θ)) =
      test c j (2 * Real.cos θ) := by
  let P (a : ℕ) := Real.cos (((a : ℝ) - b) * θ)
  have recP (i : ℕ) (hi : L < i) :
      P (i+1) + v i * P (i-1) = 2 * Real.cos θ * P i := by
    have hi1 : 1 ≤ i := by omega
    unfold P
    rw [hu i hi, one_mul, Nat.cast_add, Nat.cast_sub hi1, Nat.cast_one,
      show ((i : ℝ) + 1 - b)*θ = ((i : ℝ) - b)*θ + θ by ring,
      show ((i : ℝ) - 1 - b)*θ = ((i : ℝ) - b)*θ - θ by ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hb : P b = 1 := by simp [P]
  change (∑ a ∈ range N, mix v c j a b * P a) = _
  rw [mix_far_product v c P (2 * Real.cos θ) L recP j b N h far, hb, mul_one]

/-- Nonnegativity of the initial portion of row n alone suffices
for the endpoint estimate. Apply this to the row from exists_test. -/
theorem bound_test (v c : ℕ → ℝ) (h0 : v 0 = 0) (hv : ∀ i, 0 ≤ v i)
    (mono : Monotone v) (cap : ∀ i, v i ≤ 1) (n j : ℕ) (hj : j ≤ n)
    (row : ∀ b, b ≤ n → 0 ≤ mix v c j n b) (x : ℝ) (hx : |x| ≤ 2) :
    |test c j x| ≤ test c j 2 := by
  let L := n+j
  let u (i : ℕ) := if i ≤ L then v i else 1
  have near (i : ℕ) (hi : i ≤ L) : u i = v i := if_pos hi
  have tail (i : ℕ) (hi : L < i) : u i = 1 := if_neg (not_le.mpr hi)
  have uz : u 0 = 0 := (near 0 (Nat.zero_le _)).trans h0
  have un (i : ℕ) : 0 ≤ u i := by
    rcases le_or_gt i L with h|h
    · rw [near i h]
      exact hv _
    · rw [tail i h]
      exact zero_le_one
  have um : Monotone u := by
    intro a b h
    rcases le_or_gt b L with hb|hb
    · rw [near b hb, near a (h.trans hb)]
      exact mono h
    rw [tail b hb]
    rcases le_or_gt a L with ha|ha
    · rw [near a ha]
      exact cap a
    exact (tail a ha).le
  have initial (b : ℕ) (hb : b ≤ n) : 0 ≤ mix u c j n b := by
    rw [mix_local v u c L near j n b (by dsimp [L]; omega)]
    exact row b hb
  have low := propagate u uz un um n j hj (mix u c j)
    (mix_out u c j) initial (mix_comm u c j)
  let b := L+j+1
  let N := b+j+1
  have nb : n ≤ b := by dsimp [b, L]; omega
  have hc (a : ℕ) : 0 ≤ mix u c j a b := by
    rcases le_total b a with h|h
    · exact (low a b (nb.trans h) h).1
    have eq : b = a+(b-a) := by omega
    rw [eq, mix_reverse]
    exact mul_nonneg (weight_nonneg u un a (b-a))
      (low (a+(b-a)) a (by omega) (by omega)).1
  have atθ := cosine_eval u c L tail j b N (by dsimp [N]; omega) (by dsimp [b]; omega)
  have at0 : (∑ a ∈ range N, mix u c j a b) = test c j 2 := by
    simpa only [mul_zero, Real.cos_zero, mul_one] using atθ 0
  let θ := Real.arccos (x/2)
  have eq : 2 * Real.cos θ = x := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    rw [show Real.cos θ = x/2 from Real.cos_arccos (by linarith) (by linarith)]
    ring
  calc
    |test c j x| =
        |∑ a ∈ range N, mix u c j a b * Real.cos (((a : ℝ) - b) * θ)| := by
      rw [atθ θ, eq]
    _ ≤ ∑ a ∈ range N, |mix u c j a b * Real.cos (((a : ℝ) - b) * θ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ range N, mix u c j a b := by
      refine sum_le_sum fun a _ => ?_
      rw [abs_mul, abs_of_nonneg (hc a)]
      exact mul_le_of_le_one_right (hc a) (Real.abs_cos_le_one _)
    _ = test c j 2 := at0

lemma test_parity (c : ℕ → ℝ) (j : ℕ) (hp : ∀ i, i%2 ≠ j%2 → c i = 0) (x : ℝ) :
    test c j (-x) = (-1 : ℝ)^j * test c j x := by
  unfold test
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i%2 = j%2
  · have same : (-1 : ℝ)^i = (-1 : ℝ)^j := by
      rw [neg_one_pow_eq_pow_mod_two i, neg_one_pow_eq_pow_mod_two j, h]
    rw [show -x = (-1 : ℝ)*x by ring, mul_pow, same]
    ring
  · rw [hp i h, zero_mul, zero_mul, mul_zero]

end
end DesignWalk
namespace DesignWalk
noncomputable section
open Finset

set_option maxHeartbeats 1800000

/-- The contributions of the low columns isolate a single coefficient.
All high columns contribute nonpositively. -/
theorem matrix_bound (v c g U : ℕ → ℝ) (n j m N : ℕ) (h0 : v 0 = 0)
    (jp : 1 ≤ j) (hj : j ≤ n) (hm : n-j ≤ m) (hN : n < N)
    (cp : ∀ i, i%2 ≠ j%2 → c i = 0)
    (row : ∀ b, b ≤ n → mix v c j n b = if b+j = n then 1 else 0)
    (good : ∀ a b, n ≤ a → 0 ≤ mix v c j a b)
    (gp : ∀ a, a%2 ≠ n%2 → a < N → U a=0)
    (gt : ∀ b, n ≤ b → b ≤ m → g b ≤ 0)
    (lo : ∀ a, a < n → U a = 0)
    (pos : ∀ a, n ≤ a → a < N → 0 ≤ U a)
    (gap : ∀ a, n < a → a < n+j → a%2 = n%2 → U a = 0) :
    (∑ b ∈ range (m+1), g b * ∑ a ∈ range N, mix v c j a b * U a) ≤
      g (n-j) * U n := by
  have single (b : ℕ) (hb : b < n) (par : (b+j)%2 = n%2) :
      (∑ a ∈ range N, mix v c j a b * U a) = mix v c j n b * U n := by
    refine sum_eq_single n ?_ ?_
    · intro a ha ane
      rcases lt_or_gt_of_ne ane with low|high
      · rw [lo a low, mul_zero]
      by_cases out : b+j < a
      · rw [mix_out v c j a b out, zero_mul]
      by_cases ap : a%2 = n%2
      · rw [gap a high (by omega) ap, mul_zero]
      rw [mix_parity v c h0 j cp a b (by omega), zero_mul]
    · intro notin
      exact (notin (mem_range.mpr hN)).elim
  have mem : n-j ∈ range (m+1) := mem_range.mpr (by omega)
  calc
    _ ≤ ∑ b ∈ range (m+1), if b = n-j then g b * U n else 0 := by
      refine sum_le_sum fun b hb => ?_
      by_cases par : (b+j)%2 = n%2
      · rcases lt_or_ge b n with low|high
        · rw [single b low par, row b low.le]
          by_cases eq : b = n-j
          · simp only [if_pos (show b+j = n by omega), if_pos eq, one_mul, le_refl]
          · simp only [if_neg (show b+j ≠ n by omega), if_neg eq, zero_mul,
              mul_zero, le_refl]
        · have hb' := mem_range.mp hb
          have nn : 0 ≤ ∑ a ∈ range N, mix v c j a b * U a := by
            refine sum_nonneg fun a ha => ?_
            rcases lt_or_ge a n with alow|ahigh
            · simp [lo a alow]
            exact mul_nonneg (good a b ahigh) (pos a ahigh (mem_range.mp ha))
          rw [if_neg (show b ≠ n-j by omega)]
          exact mul_nonpos_of_nonpos_of_nonneg (gt b high (by omega)) nn
      · have ne : b ≠ n-j := by omega
        rw [if_neg ne]
        have zero : (∑ a ∈ range N,mix v c j a b * U a)=0 := by
          refine sum_eq_zero fun a ha => ?_
          by_cases h : a%2 = n%2
          · rw [mix_parity v c h0 j cp a b (by omega),zero_mul]
          rw [gp a h (mem_range.mp ha),mul_zero]
        rw [zero,mul_zero]
    _ = _ := by rw [sum_ite_eq', if_pos mem]

/-- Any linear functional on the finite linear combinations can be
evaluated after expanding products. This version uses a functional
defined on all functions, e.g. a difference of two finite quadratures. -/
lemma mix_pairing (v c g : ℕ → ℝ) (P : ℕ → ℝ → ℝ)
    (recP : ∀ x b, P (b+1) x + v b * P (b-1) x = x * P b x)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (j m N : ℕ) (h : m+j < N) :
    L (fun x => test c j x * ∑ b ∈ range (m+1), g b * P b x) =
      ∑ b ∈ range (m+1), g b * ∑ a ∈ range N, mix v c j a b * L (P a) := by
  have e : (fun x => test c j x * ∑ b ∈ range (m+1), g b * P b x) =
      ∑ b ∈ range (m+1), g b • ∑ a ∈ range N, mix v c j a b • P a := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have hb' := mem_range.mp hb
    rw [mix_product v c (fun i => P i x) x (recP x) j b N (by omega)]
    ring
  rw [e]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The sign implication, using a lower bound on the tested input
under the difference of the two quadratures. -/
theorem sign_of_pairing (v c g : ℕ → ℝ) (P : ℕ → ℝ → ℝ)
    (recP : ∀ x b, P (b+1) x + v b * P (b-1) x = x * P b x)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (n j m N : ℕ) (h0 : v 0 = 0)
    (jp : 1 ≤ j) (hj : j ≤ n) (hm : n-j ≤ m) (hN : m+j < N)
    (cp : ∀ i, i%2 ≠ j%2 → c i = 0)
    (row : ∀ b, b ≤ n → mix v c j n b = if b+j = n then 1 else 0)
    (good : ∀ a b, n ≤ a → 0 ≤ mix v c j a b)
    (gp : ∀ a, a%2 ≠ n%2 → a < N → L (P a)=0)
    (gt : ∀ b, n ≤ b → b ≤ m → g b ≤ 0)
    (lo : ∀ a, a < n → L (P a) = 0)
    (pos : ∀ a, n ≤ a → a < N → 0 ≤ L (P a))
    (first : 0 < L (P n))
    (gap : ∀ a, n < a → a < n+j → a%2 = n%2 → L (P a) = 0)
    (testOK : 0 ≤ L (fun x => test c j x * ∑ b ∈ range (m+1), g b * P b x)) :
    0 ≤ g (n-j) := by
  rw [mix_pairing v c g P recP L j m N hN] at testOK
  have bnd := matrix_bound v c g (fun i => L (P i)) n j m N h0 jp hj hm (by omega)
    cp row good gp gt lo pos gap
  by_contra! bad
  exact (not_lt.mpr (testOK.trans bnd)) (mul_neg_of_neg_of_pos bad first)

end
end DesignWalk

open Finset DesignWalk
set_option maxHeartbeats 1800000

theorem monic_recurrence_moment_gap_sign (v : ℕ → ℝ) (v0 : v 0=0)
    (pos : ∀ i, 0 ≤ v i) (mono : Monotone v) (cap : ∀ i, v i ≤ 1)
    (P : ℕ → ℝ → ℝ) (recP : ∀ x b, P (b+1) x + v b*P (b-1) x = x*P b x)
    (n j m : ℕ) (jp : 1 ≤ j) (hj : j ≤ n) (hm : n-j ≤ m)
    (g : ℕ → ℝ) (gt : ∀ b, n ≤ b → b ≤ m → g b ≤ 0)
    (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (lo : ∀ a, a < n → L (P a)=0)
    (par : ∀ a, a%2 ≠ n%2 → a ≤ m+j → L (P a)=0)
    (hi : ∀ a, n ≤ a → a ≤ m+j → 0 ≤ L (P a))
    (first : 0 < L (P n))
    (gap : ∀ a, n < a → a < n+j → a%2=n%2 → L (P a)=0)
    (bound : ∀ H : ℝ → ℝ, (∀ x, |x| ≤ 2 → H x ≤ H 2) →
      0 ≤ L (fun x => H x * ∑ b ∈ range (m+1), g b*P b x)) :
    0 ≤ g (n-j) := by
  obtain ⟨c,_,_,cp,row,good,_⟩ := exists_test v v0 pos mono n j hj
  refine sign_of_pairing v c g P recP L n j m (m+j+1) v0 jp hj hm (by omega)
    cp row good (fun a h hN => par a h (by omega)) gt lo (fun a ha h => hi _ ha (by omega)) first gap (bound _ ?_)
  intro x hx
  exact (le_abs_self _).trans (bound_test v c v0 pos mono cap n j hj
    (fun b _ => good n b le_rfl) x hx)
