import AFTD.Prelude

/-!
# odd_prime_extra_rounding

Topic: graphs   Node: 362f71dbe117

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For each real B ≥ 1 there is a positive integer M ≥ B such that for every η > 0 the following holds for all sufficiently large natural n and every integer d ≥ 2. Put s=log(2)/log(2n) and R=2n/d as a real number. When R ≥ M we have n/d+B ≤ n d^(s−1), and when R ≤ M we have R ≤ (1+η)n d^(s−1).
-/

open Filter Topology in
theorem odd_prime_extra_rounding (B : ℝ) (hB : 1 ≤ B) :
    ∃ M : ℕ, 1 ≤ M ∧ B ≤ (M:ℝ) ∧ ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ, 2 ≤ d →
        let s := Real.log 2 / Real.log (2*(n:ℝ))
        let R := 2*(n:ℝ)/d
        ((M:ℝ) ≤ R → (n:ℝ)/d + B ≤ n * (d:ℝ)^(s-1)) ∧
        (R ≤ (M:ℝ) → R ≤ (1+η)*((n:ℝ)*(d:ℝ)^(s-1))) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (4*B)
  have m1 : (1:ℝ) ≤ M := by linarith
  have m0 : (0:ℝ) < M := by linarith
  refine ⟨M,by exact_mod_cast m1,by linarith,?_⟩
  intro η hη
  have big : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ratio : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have small : Tendsto (fun n : ℕ => 4*B*(Real.log (2*(n:ℝ))/(2*n))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,Function.comp_def] using (ratio.comp big).const_mul (4*B)
  have expo : Tendsto (fun n : ℕ => Real.log 2 / Real.log (2*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp big)
  have mpow : Tendsto (fun n : ℕ => (M:ℝ)^(Real.log 2 / Real.log (2*(n:ℝ))))
      atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x:=(M:ℝ))).rpow expo (Or.inl m0.ne')
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply eventually_atTop.1
  filter_upwards [big.eventually (eventually_gt_atTop (2*(M:ℝ))),
    small.eventually (gt_mem_nhds (mul_pos log2 log2)),
    mpow.eventually (gt_mem_nhds (show (1:ℝ) < 4/3 by norm_num)),
    mpow.eventually (gt_mem_nhds (show (1:ℝ) < 1+η by linarith))] with n hn he hf hg
  intro d hd s R
  let x := 2*(n:ℝ)
  let y := x/(M:ℝ)
  change 2*(M:ℝ) < x at hn
  change 4*B*(Real.log x / x) < Real.log 2 * Real.log 2 at he
  change (M:ℝ)^s < 4/3 at hf
  change (M:ℝ)^s < 1+η at hg
  have x2 : 2 < x := by linarith
  have x0 : 0 < x := by linarith
  have y2 : 2 < y := (lt_div_iff₀ m0).mpr hn
  have y0 : 0 < y := by linarith
  have xl : 0 < Real.log x := Real.log_pos (by linarith)
  have s0 : 0 ≤ s := (div_pos log2 xl).le
  have s1 : s ≤ 1 := (div_le_one xl).mpr (Real.log_le_log (by norm_num) x2.le)
  have d2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (0:ℝ) < d := by linarith
  have ms : 0 < (M:ℝ)^s := Real.rpow_pos_of_pos m0 _
  have xp : x^s = 2 := by
    rw [Real.rpow_def_of_pos x0,show Real.log x * s = Real.log 2 from
      mul_div_cancel₀ _ xl.ne',Real.exp_log (by norm_num)]
  have yp : y^s = 2/(M:ℝ)^s := by
    unfold y
    rw [Real.div_rpow x0.le m0.le,xp]
  constructor
  · intro h
    have dy : (d:ℝ) ≤ y := by
      unfold y
      rw [le_div_iff₀ m0,mul_comm (d:ℝ) (M:ℝ)]
      exact (le_div_iff₀ d0).mp h
    have lo : (n:ℝ)+B*2 ≤ n*(2:ℝ)^s := by
      have hc : B*2 ≤ (n:ℝ)*(Real.log 2*s) := by
        change B*2 ≤ (n:ℝ)*(Real.log 2*(Real.log 2/Real.log x))
        rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ xl]
        rw [← mul_div_assoc,div_lt_iff₀ x0] at he
        have e : 4*B*Real.log x < Real.log 2 * Real.log 2 * (2*(n:ℝ)) := he
        linarith only [e]
      rw [Real.rpow_def_of_pos (by norm_num)]
      linarith only [hc,mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (Real.log 2*s)) (Nat.cast_nonneg (α:=ℝ) n)]
    have hi : (n:ℝ)+B*y ≤ n*y^s := by
      have q : 3/2 ≤ y^s := by
        rw [yp,le_div_iff₀ ms]
        linarith only [hf]
      have cost : B*y ≤ (n:ℝ)/2 := by
        unfold y x
        rw [← mul_div_assoc,div_le_iff₀ m0]
        linarith only [mul_le_mul_of_nonneg_left hM.le (Nat.cast_nonneg (α:=ℝ) n)]
      linarith only [cost,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) n)]
    let u := (y-d)/(y-2)
    let v := ((d:ℝ)-2)/(y-2)
    have hh : 0 < y-2 := by linarith
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr dy) hh.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr d2) hh.le
    have h1 : u+v = 1 := by unfold u v; field_simp; ring
    have h2 : u*2+v*y = d := by unfold u v; field_simp; ring
    have hc := (Real.concaveOn_rpow s0 s1).2
      (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show y ∈ Set.Ici 0 from y0.le) hu hv h1
    simp only [smul_eq_mul,h2] at hc
    rw [Real.rpow_sub d0,Real.rpow_one,← mul_div_assoc,le_div_iff₀ d0,
      add_mul,div_mul_cancel₀ _ d0.ne']
    calc
      _ = (u+v)*n + B*(u*2+v*y) := by rw [h1,h2,one_mul]
      _ = u*((n:ℝ)+B*2)+v*((n:ℝ)+B*y) := by ring
      _ ≤ u*((n:ℝ)*(2:ℝ)^s)+v*((n:ℝ)*y^s) := add_le_add
        (mul_le_mul_of_nonneg_left lo hu) (mul_le_mul_of_nonneg_left hi hv)
      _ = (n:ℝ)*(u*(2:ℝ)^s+v*y^s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  intro h
  have yd : y ≤ (d:ℝ) := by
    unfold y
    rw [div_le_iff₀ m0,mul_comm (d:ℝ) (M:ℝ)]
    exact (div_le_iff₀ d0).mp h
  have cmp : 2 ≤ (1+η)*(d:ℝ)^s := by
    calc
      _ = (M:ℝ)^s*y^s := by rw [yp,mul_div_cancel₀ _ ms.ne']
      _ ≤ _ := mul_le_mul hg.le (Real.rpow_le_rpow y0.le yd s0)
        (Real.rpow_nonneg y0.le _) (by linarith)
  change 2*(n:ℝ)/d ≤ _
  rw [Real.rpow_sub d0,Real.rpow_one,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ d0.le
  exact (mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (by ring)
