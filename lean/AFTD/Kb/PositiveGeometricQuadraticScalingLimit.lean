import AFTD.Prelude

/-!
# positive_geometric_quadratic_scaling_limit

Topic: analysis   Node: 0fa9700c81ef

Provenance: helper lemma. Critical-window campaign OP-3076

For a positive real sequence contracting geometrically, if its successive scaled terms differ by at most a nonnegative constant times the square of the current term, then multiplying the nth term by the nth power of the positive scaling factor converges to a strictly positive real limit.
-/

open Filter Finset
open scoped Topology BigOperators

theorem positive_geometric_quadratic_scaling_limit    (d : ℕ → ℝ) (lam θ C : ℝ) (hlam : 0 < lam) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hd : ∀ n, 0 < d n) (hcontract : ∀ n, d (n+1) ≤ θ * d n)
    (herror : ∀ n, |lam*d (n+1)-d n| ≤ C*(d n)^2) :
    ∃ z : ℝ, 0 < z ∧ Tendsto (fun n : ℕ => lam^n*d n) atTop (nhds z) := by
  have geometric (n : ℕ) : d n ≤ d 0 * θ^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        d (n+1) ≤ θ*d n := hcontract n
        _ ≤ θ*(d 0*θ^n) := mul_le_mul_of_nonneg_left ih hθ0
        _ = d 0*θ^(n+1) := by rw [pow_succ]; ring
  have dsum : Summable d := by
    apply Summable.of_nonneg_of_le (fun n => (hd n).le) geometric
    exact (summable_geometric_of_lt_one hθ0 hθ1).mul_left (d 0)
  let e (n : ℕ) : ℝ := lam*d (n+1)/d n-1
  have ebound (n : ℕ) : ‖e n‖ ≤ C*d n := by
    have hdn : 0 < d n := hd n
    have hh : |lam*d (n+1)-d n| / d n ≤ (C*(d n)^2)/d n :=
      div_le_div_of_nonneg_right (herror n) hdn.le
    have heq : e n = (lam*d (n+1)-d n)/d n := by
      dsimp [e]
      field_simp
      <;> ring
    rw [Real.norm_eq_abs,heq,abs_div,abs_of_pos hdn]
    calc
      |lam*d (n+1)-d n| / d n ≤ (C*(d n)^2)/d n := hh
      _ = C*d n := by field_simp <;> ring
  have esum : Summable e := (dsum.mul_left C).of_norm_bounded ebound
  have hlog := Real.summable_log_one_add_of_summable esum
  have hfactor (n : ℕ) : 0 < 1+e n := by
    dsimp [e]
    have : 0 < lam*d (n+1)/d n := div_pos (mul_pos hlam (hd (n+1))) (hd n)
    linarith
  have hp := Real.hasProd_of_hasSum_log hfactor hlog.hasSum
  have htend := hp.tendsto_prod_nat.mul_const (d 0)
  have telescoping (n : ℕ) : (∏ i ∈ range n, (1+e i)) * d 0 = lam^n*d n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, pow_succ]
      have fac : 1+e n = lam*d (n+1)/d n := by dsimp [e]; ring
      rw [fac]
      have hn : d n ≠ 0 := (hd n).ne'
      calc
        (∏ i ∈ range n, (1+e i)) * (lam*d (n+1)/d n) * d 0 =
            ((∏ i ∈ range n, (1+e i)) * d 0) * (lam*d (n+1)/d n) := by ring
        _ = (lam^n*d n) * (lam*d (n+1)/d n) := by rw [ih]
        _ = _ := by field_simp [hn] <;> ring
  refine ⟨Real.exp (∑' n, Real.log (1+e n))*d 0, mul_pos (Real.exp_pos _) (hd 0), ?_⟩
  exact htend.congr' (Filter.Eventually.of_forall (fun n => telescoping n))
