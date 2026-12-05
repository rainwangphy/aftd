import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionConditionalCountCertificate
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Supp
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# prior_blind_contention_finite_poisson_certificate

Topic: online_algorithms   Node: e2d0c1396b97

Provenance: original. Related work: OP-3053, proposed following arXiv:2612.01408 and arXiv:2406.15876. See also arXiv:2105.11992 for independent activations.

For any positive integer capacity k and independence order t at least one, take any finite list of nonnegative integer counts with positive real weights. Suppose that for every j from zero through t−1 their weighted average of binomial(h,j) equals k^j/j!, the corresponding Poisson(k) binomial moment. Then the prior-blind uniform contention value at order t and capacity k is at most the weighted average of min(k,h+1)/(h+1) on these counts. Repeated counts are allowed.
-/

open Finset Filter Polynomial
open scoped Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private theorem prior_blind_contention_sparse_count_limit {I : Type*} [Fintype I]
    (k t : ℕ) (hk : 0 < k) (ht : 1 ≤ t) (a : I → ℕ)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (z : ℕ → I → ℝ)
    (hlim : ∀ i, Tendsto (fun N => z N i) atTop (𝓝 (w i)))
    (hmom : ∀ᶠ N : ℕ in atTop, ∀ j : Fin t,
      (∑ i, z N i * ((a i).choose j.val : ℝ)) =
        (N.choose j.val : ℝ) * ((k : ℝ) / (N + 1)) ^ j.val) :
    prior_blind_uniform_contention_value t k ≤
      ∑ i, w i * ((min k (a i+1) : ℕ) / ((a i : ℝ)+1)) := by
  classical
  let p (N : ℕ) : ℝ := k / ((N : ℝ) + 1)
  have ppos (N : ℕ) : 0 < p N := by dsimp [p]; positivity
  have pzero : Tendsto p atTop (𝓝 0) := by
    simpa [p, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k : ℝ)
  have prod (N : ℕ) : (N : ℝ) * p N = (k : ℝ) - p N := by
    dsimp [p]; field_simp <;> ring
  have rate : Tendsto (fun N : ℕ => (N : ℝ) * p N) atTop (𝓝 (k : ℝ)) := by
    simp only [prod]
    simpa using (tendsto_const_nhds (x := (k : ℝ))).sub pzero
  let Q (N h : ℕ) := ∑ i, if a i = h then z N i else 0
  have qlim (h : ℕ) : Tendsto (fun N => Q N h) atTop
      (𝓝 (∑ i, if a i = h then w i else 0)) := by
    apply tendsto_finsetSum
    intro i _
    by_cases eq : a i = h
    · simpa [eq] using hlim i
    · simp [eq, tendsto_const_nhds]
  let b (N h : ℕ) := (N.choose h : ℝ) * p N ^ h * (1-p N) ^ (N-h)
  have below (i : I) : ∀ᶠ N : ℕ in atTop, p N * Q N (a i) < b N (a i) := by
    have L : Tendsto (fun N => p N * Q N (a i)) atTop (𝓝 0) := by
      simpa using pzero.mul (qlim (a i))
    apply L.eventually_lt (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop (a i) rate)
    positivity
  have support : ∀ᶠ N : ℕ in atTop, ∀ i, a i ≤ N :=
    eventually_all.2 (fun i => eventually_ge_atTop (a i))
  have pos : ∀ᶠ N : ℕ in atTop, ∀ i, 0 < z N i :=
    eventually_all.2 (fun i => (hlim i).eventually (Ioi_mem_nhds (hw i)))
  let R (h : ℕ) : ℝ := (min k (h+1) : ℕ) / ((h : ℝ)+1)
  have L : Tendsto (fun N => ∑ i, z N i * R (a i)) atTop (𝓝 (∑ i, w i * R (a i))) :=
    tendsto_finsetSum _ (fun i _ => (hlim i).mul_const _)
  apply ge_of_tendsto L
  filter_upwards [support, pos, eventually_all.2 below, hmom, eventually_ge_atTop k] with N supp nonneg dom moments large
  have psmall : p N ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < (N : ℝ)+1)).2
    have : (k:ℝ) ≤ N := by exact_mod_cast large
    linarith
  have cap : ((N+1:ℕ):ℝ)*p N ≤ k := by
    dsimp [p]; push_cast; apply le_of_eq; field_simp <;> ring
  have regroup (f : ℕ → ℝ) :
      (∑ h ∈ range (N+1), Q N h * f h) = ∑ i, z N i * f (a i) := by
    simp only [Q, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [eq_comm, mem_range, Nat.lt_succ_iff, supp i]
  have allDom (h : ℕ) (_hh : h ≤ N) : p N * Q N h ≤ b N h := by
    by_cases ex : ∃ i, a i = h
    · obtain ⟨i, rfl⟩ := ex
      exact (dom i).le
    · have absent : ∀ i, a i ≠ h := by simpa using ex
      simp only [Q, if_neg (absent _), sum_const_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (ppos N).le _))
        (pow_nonneg (sub_nonneg.mpr psmall) _)
  have cert := prior_blind_contention_conditional_count_certificate N k t (by omega) ht (p N)
    (ppos N) psmall cap (Q N) (fun h _ => sum_nonneg (fun i _ => by
      by_cases hi : a i = h <;> simp [hi, (nonneg i).le])) allDom
    (fun j _ jt => (regroup (fun h => (h.choose j : ℝ))).trans (moments ⟨j,jt⟩))
  exact cert.trans_eq (regroup R)

private theorem prior_blind_contention_poisson_count_obstruction {I : Type*} [Fintype I]
    (k t : ℕ) (hk : 0 < k) (ht : 1 ≤ t) (a : I → ℕ)
    (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hm : ∀ j : Fin t, (∑ i, w i * ((a i).choose j.val : ℝ)) =
      (k : ℝ)^j.val / j.val.factorial)
    (L : I → Fin t → ℝ)
    (hL : ∀ l j : Fin t, (∑ i, L i l * ((a i).choose j.val : ℝ)) =
      if l = j then 1 else 0) :
    prior_blind_uniform_contention_value t k ≤
      ∑ i, w i * ((min k (a i+1) : ℕ) / ((a i : ℝ)+1)) := by
  classical
  let p (N : ℕ) : ℝ := k / ((N : ℝ) + 1)
  have pzero : Tendsto p atTop (𝓝 0) := by
    simpa [p, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k : ℝ)
  have prod (N : ℕ) : (N : ℝ) * p N = (k : ℝ) - p N := by
    dsimp [p]; field_simp <;> ring
  have rate : Tendsto (fun N : ℕ => (N : ℝ) * p N) atTop (𝓝 (k : ℝ)) := by
    simp only [prod]
    simpa using (tendsto_const_nhds (x := (k : ℝ))).sub pzero
  let e (N : ℕ) (j : Fin t) := (N.choose j.val : ℝ) * (p N)^j.val -
    (k : ℝ)^j.val / j.val.factorial
  have small (j : Fin t) : Tendsto (fun N => e N j) atTop (𝓝 0) := by
    simpa [e] using (ProbabilityTheory.tendsto_choose_mul_pow_atTop j.val rate).sub
      (tendsto_const_nhds (x := (k : ℝ)^j.val / j.val.factorial))
  let z (N : ℕ) (i : I) := w i + ∑ l, e N l * L i l
  apply prior_blind_contention_sparse_count_limit k t hk ht a w hw z
  · intro i
    have hz : Tendsto (fun N => ∑ l, e N l * L i l) atTop (𝓝 (∑ l, (0:ℝ) * L i l)) :=
      tendsto_finsetSum _ (fun l _ => (small l).mul_const _)
    simpa [z] using (tendsto_const_nhds (x := w i)).add hz
  · apply Eventually.of_forall
    intro N j
    have adjust : (∑ i, (∑ l, e N l * L i l) * ((a i).choose j.val : ℝ)) = e N j := by
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum, hL]
      simp [mul_ite]
    simp only [z, add_mul, sum_add_distrib]
    rw [hm, adjust]
    dsimp [e,p]
    ring

private theorem finite_binomial_moment_coordinate_dual (t : ℕ) :
    ∃ L : Fin t → Fin t → ℝ, ∀ l j : Fin t,
      (∑ i, L i l * (i.val.choose j.val : ℝ)) = if l = j then 1 else 0 := by
  classical
  let A : Matrix (Fin t) (Fin t) ℝ := fun i j => (i.val.choose j.val : ℝ)
  have tri : A.IsLowerTriangular := by
    intro i j h
    simp [A, Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
  have det : A.det = 1 := by rw [Matrix.det_of_isLowerTriangular A tri]; simp [A]
  have inv := Matrix.nonsing_inv_mul A (show IsUnit A.det by rw [det]; exact isUnit_one)
  refine ⟨fun i l => A⁻¹ l i, fun l j => ?_⟩
  calc
    _ = (A⁻¹*A) l j := (Matrix.mul_apply (M := A⁻¹) (N := A) (i := l) (k := j)).symm
    _ = _ := by rw [inv, Matrix.one_apply]

private theorem finite_binomial_count_factorial_moments (N j : ℕ) (hj : j ≤ N) (p : ℝ) :
    (∑ h ∈ range (N+1), ((N.choose h : ℝ) * p^h * (1-p)^(N-h)) *
      (h.choose j : ℝ)) = (N.choose j:ℝ)*p^j := by
  rw [show N+1 = j+(N-j+1) by omega, sum_range_add]
  have zero : (∑ h ∈ range j, ((N.choose h:ℝ)*p^h*(1-p)^(N-h))*(h.choose j:ℝ)) = 0 := by
    apply sum_eq_zero
    intro h hh
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hh)]
  rw [zero,zero_add]
  have row (h : ℕ) (hh : h ∈ range (N-j+1)) :
      ((N.choose (j+h):ℝ)*p^(j+h)*(1-p)^(N-(j+h)))*((j+h).choose j:ℝ) =
      ((N.choose j:ℝ)*p^j)*(p^h*(1-p)^(N-j-h)*((N-j).choose h:ℝ)) := by
    have id : (N.choose (j+h):ℝ)*((j+h).choose j:ℝ) = (N.choose j:ℝ)*((N-j).choose h:ℝ) := by
      exact_mod_cast (by simpa using (Nat.choose_mul (n := N) (Nat.le_add_right j h)) :
        N.choose (j+h)*(j+h).choose j=N.choose j*(N-j).choose h)
    rw [pow_add,show N-(j+h) = N-j-h by omega]
    linear_combination p^j*p^h*(1-p)^(N-j-h)*id
  rw [sum_congr rfl row, ← mul_sum, ← add_pow]
  simp

private theorem positive_finite_poisson_moment_distribution (k t : ℕ) (hk : 0 < k) :
    ∃ (N : ℕ) (w : Fin (N+1) → ℝ) (L : Fin (N+1) → Fin t → ℝ),
      (∀ i, 0 < w i) ∧
      (∀ j : Fin t, (∑ i, w i * (i.val.choose j.val : ℝ)) =
        (k:ℝ)^j.val / j.val.factorial) ∧
      ∀ l j : Fin t, (∑ i, L i l * (i.val.choose j.val : ℝ)) =
        if l = j then 1 else 0 := by
  classical
  obtain ⟨U,hU⟩ := finite_binomial_moment_coordinate_dual t
  let p (N : ℕ) : ℝ := k / ((N : ℝ) + 1)
  have pzero : Tendsto p atTop (𝓝 0) := by
    simpa [p, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k : ℝ)
  have prod (N : ℕ) : (N : ℝ) * p N = (k : ℝ) - p N := by
    dsimp [p]; field_simp <;> ring
  have rate : Tendsto (fun N : ℕ => (N : ℝ) * p N) atTop (𝓝 (k : ℝ)) := by
    simp only [prod]
    simpa using (tendsto_const_nhds (x := (k : ℝ))).sub pzero
  let e (N : ℕ) (j : Fin t) := (k : ℝ)^j.val / j.val.factorial -
    (N.choose j.val : ℝ) * (p N)^j.val
  have small (j : Fin t) : Tendsto (fun N => e N j) atTop (𝓝 0) := by
    simpa [e] using (tendsto_const_nhds (x := (k : ℝ)^j.val / j.val.factorial)).sub
      (ProbabilityTheory.tendsto_choose_mul_pow_atTop j.val rate)
  let b (N h : ℕ) := (N.choose h : ℝ) * p N^h * (1-p N)^(N-h)
  let C (N : ℕ) (i : Fin t) := ∑ l, e N l * U i l
  have corrected (i : Fin t) : ∀ᶠ N : ℕ in atTop, 0 < b N i.val + C N i := by
    have err : Tendsto (fun N => C N i) atTop (𝓝 (∑ l, (0:ℝ)*U i l)) :=
      tendsto_finsetSum _ (fun l _ => (small l).mul_const _)
    have corr : Tendsto (fun N => b N i.val + C N i) atTop
        (𝓝 (Real.exp (-(k:ℝ)) * (k:ℝ)^i.val / i.val.factorial)) := by
      simpa [b] using (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop i.val rate).add err
    exact corr.eventually (Ioi_mem_nhds (by positivity))
  have ex := (eventually_all.2 corrected).and ((eventually_ge_atTop t).and (eventually_ge_atTop k))
  obtain ⟨N, pos, Nt, Nk⟩ := ex.exists
  let ext (f : Fin t → ℝ) (i : Fin (N+1)) := if hi : i.val < t then f ⟨i.val,hi⟩ else 0
  have trim (f : Fin t → ℝ) (j : Fin t) :
      (∑ i, ext f i * (i.val.choose j.val : ℝ)) = ∑ i, f i * (i.val.choose j.val : ℝ) := by
    let g (h : ℕ) := (if hh : h < t then f ⟨h,hh⟩ else 0) * (h.choose j.val : ℝ)
    change (∑ i : Fin (N+1), g i.val) = _
    rw [Fin.sum_univ_eq_sum_range]
    rw [show N+1 = t + (N+1-t) by omega, sum_range_add]
    have z : (∑ h ∈ range (N+1-t), g (t+h)) = 0 := by
      apply sum_eq_zero
      intro h _
      simp [g]
    rw [z,add_zero, ← Fin.sum_univ_eq_sum_range]
    simp [g]
  refine ⟨N, fun i => b N i.val + ext (C N) i, fun i l => ext (fun h => U h l) i, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < t
    · simpa [ext,hi] using pos ⟨i.val,hi⟩
    · have p0 : 0 < p N := by dsimp [p]; positivity
      have p1 : p N < 1 := by
        apply (div_lt_one (by positivity : (0:ℝ)<(N:ℝ)+1)).2
        have NK : (k:ℝ) ≤ N := by exact_mod_cast Nk
        linarith
      have bin : 0 < (N.choose i.val:ℝ) := by exact_mod_cast Nat.choose_pos (show i.val ≤ N by omega)
      simp only [ext, dif_neg hi, add_zero, b]
      positivity
  · intro j
    simp only [add_mul, sum_add_distrib, trim]
    have bin : (∑ i : Fin (N+1), b N i.val * (i.val.choose j.val : ℝ)) =
        (N.choose j.val:ℝ)*(p N)^j.val := by
      rw [Fin.sum_univ_eq_sum_range (fun h : ℕ => b N h * (h.choose j.val : ℝ))]
      exact finite_binomial_count_factorial_moments N j.val (by omega) (p N)
    have correct : (∑ i : Fin t, C N i * (i.val.choose j.val : ℝ)) = e N j := by
      simp only [C, sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum, hU]
      simp [mul_ite]
    rw [bin, correct]
    dsimp [e]; ring
  · intro l j
    exact (trim (fun h => U h l) j).trans (hU l j)

theorem prior_blind_contention_finite_poisson_certificate {I : Type*} [Fintype I]
    (k t : ℕ) (hk : 0 < k) (ht : 1 ≤ t) (a : I → ℕ)
    (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hm : ∀ j : Fin t, (∑ i, w i * ((a i).choose j.val : ℝ)) =
      (k : ℝ)^j.val / j.val.factorial) :
    prior_blind_uniform_contention_value t k ≤
      ∑ i, w i * ((min k (a i+1) : ℕ) / ((a i : ℝ)+1)) := by
  classical
  obtain ⟨N,v,U,hv,hvM,hU⟩ := positive_finite_poisson_moment_distribution k t hk
  let R (h : ℕ) : ℝ := (min k (h+1) : ℕ)/((h:ℝ)+1)
  let a' : I ⊕ Fin (N+1) → ℕ := Sum.elim a Fin.val
  let L : I ⊕ Fin (N+1) → Fin t → ℝ := Sum.elim (fun _ _ => 0) U
  have dual (l j : Fin t) : (∑ i, L i l * ((a' i).choose j.val : ℝ)) = if l=j then 1 else 0 := by
    simp [Fintype.sum_sum_type,L,a',hU]
  let A := ∑ i, w i * R (a i)
  let B := ∑ i : Fin (N+1), v i * R i.val
  have mixture (d : ℝ) (d0 : 0 < d) (d1 : d < 1) :
      prior_blind_uniform_contention_value t k ≤ (1-d)*A+d*B := by
    let W : I ⊕ Fin (N+1) → ℝ := Sum.elim (fun i => (1-d)*w i) (fun i => d*v i)
    have W0 (i) : 0 < W i := by
      cases i with
      | inl i => exact mul_pos (sub_pos.mpr d1) (hw i)
      | inr i => exact mul_pos d0 (hv i)
    have M (j : Fin t) : (∑ i, W i * ((a' i).choose j.val : ℝ)) = (k:ℝ)^j.val / j.val.factorial := by
      simp only [Fintype.sum_sum_type, W, a', Sum.elim_inl, Sum.elim_inr, mul_assoc, ← mul_sum, hm, hvM]
      ring
    have b := prior_blind_contention_poisson_count_obstruction k t hk ht a' W W0 M L dual
    change prior_blind_uniform_contention_value t k ≤ ∑ i, W i * R (a' i) at b
    simpa [Fintype.sum_sum_type, W, a', A, B, mul_assoc, mul_sum] using b
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have dz : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim : Tendsto (fun n => (1-d n)*A+d n*B) atTop (𝓝 A) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub dz).mul_const A).add (dz.mul_const B)
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply mixture
  · dsimp [d]; positivity
  · dsimp [d]; apply (div_lt_one (by positivity)).2
    have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith
