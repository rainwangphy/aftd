import AFTD.Prelude

/-!
# op3950_weighted_count

Topic: combinatorics   Node: c944d534ea4e

Provenance: helper lemma. For OP-3950, the two-polynomial bound motivated by arXiv:2612.17520 §4.4 and arXiv:2612.00830 §2. Uses the all-order radial transport and quadratic form estimates of OP-3583.

On N>0 indices let w be positive weights and F a nonnegative matrix with constant diagonal D. Suppose c≤1 and the corrections L make c(wᵢ−wⱼ)²/2+Lᵢⱼ nonnegative for all pairs. If the sum of wᵢwⱼFᵢⱼ+Lᵢⱼ is at most (Σwᵢ)², the uncorrected sum is at most cNΣwᵢ²+(1−c)(Σwᵢ)² and D≤N. Equality D=N forces all residuals and all off-diagonal entries of F to vanish.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

open Finset in
theorem op3950_weighted_count {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (c D : ℝ) (hc : c ≤ 1) (F L : Fin N → Fin N → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (diag : ∀ i, F i i = D)
    (gap : ∀ i j, 0 ≤ c*(((w i)^2+(w j)^2)/2 - w i*w j) + L i j)
    (energy : (∑ i, ∑ j, (w i*w j*F i j + L i j)) ≤ (∑ i, w i)^2) :
    (∑ i, ∑ j, w i*w j*F i j) ≤ c*N*(∑ i, (w i)^2)+(1-c)*(∑ i, w i)^2 ∧
    D ≤ N ∧ (D = N → (∀ i j, c*(((w i)^2+(w j)^2)/2 - w i*w j) + L i j = 0) ∧
      ∀ i j, i ≠ j → F i j = 0) := by
  classical
  let W := ∑ i, (w i)^2
  let B := (∑ i, w i)^2
  let S := ∑ i, ∑ j, w i*w j*F i j
  let G := fun i j => c*(((w i)^2+(w j)^2)/2 - w i*w j) + L i j
  haveI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have pw : 0 < W := sum_pos (fun i _ => pow_pos (hw i) 2) univ_nonempty
  have av : (∑ i, ∑ j, ((w i)^2+(w j)^2)/2) = (N:ℝ)*W := by
    simp_rw [←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
    unfold W
    ring
  have sumG : (∑ i, ∑ j, G i j) = c*((N:ℝ)*W-B) + ∑ i, ∑ j, L i j := by
    simp only [G,sum_add_distrib,←mul_sum,sum_sub_distrib,av,←sum_mul_sum,←sq,B]
    rw [←sum_mul,←sq]
  have ub : S + (∑ i, ∑ j, G i j) ≤ c*N*W+(1-c)*B := by
    rw [sumG]
    simp only [sum_add_distrib] at energy
    change S + _ ≤ B at energy
    linarith only [energy]
  have gn (i) (_ : i ∈ univ) : 0 ≤ ∑ j, G i j := sum_nonneg fun j _ => gap i j
  have nonneg := sum_nonneg gn
  refine ⟨le_trans (le_add_of_nonneg_right nonneg) ub,?_⟩
  have cs : B ≤ (N:ℝ)*W := by
    simpa [W,B] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1:ℝ)) w
  have bound : S + (∑ i, ∑ j, G i j) ≤ (N:ℝ)*W := by
    linarith only [ub,mul_le_mul_of_nonneg_left cs (sub_nonneg.mpr hc)]
  have off : (∑ i, ∑ j ∈ univ.erase i, w i*w j*F i j) = S - D*W := by
    simp_rw [sum_erase_eq_sub (mem_univ _),diag,←sq]
    rw [sum_sub_distrib,←sum_mul,mul_comm _ D]
  have fn (i j) : 0 ≤ w i*w j*F i j := mul_nonneg (mul_pos (hw i) (hw j)).le (hF i j)
  have hn (i) (_ : i ∈ univ) : 0 ≤ ∑ j ∈ univ.erase i, w i*w j*F i j :=
    sum_nonneg fun j _ => fn i j
  have on := sum_nonneg hn
  have lo := sub_nonneg.mp (off ▸ on : 0 ≤ S-D*W)
  refine ⟨(mul_le_mul_iff_left₀ pw).mp ((lo.trans (le_add_of_nonneg_right nonneg)).trans bound),?_⟩
  intro e
  have eq : (∑ i, ∑ j, G i j) = 0 := by rw [e] at lo; linarith only [bound,lo,nonneg]
  constructor
  · intro i j
    exact (sum_eq_zero_iff_of_nonneg (fun l _ => gap i l)).mp
      ((sum_eq_zero_iff_of_nonneg gn).mp eq i (mem_univ _)) j (mem_univ _)
  intro i j h
  have eq' : (∑ i, ∑ j ∈ univ.erase i, w i*w j*F i j) = 0 := by
    rw [off,e]
    rw [e] at lo
    linarith only [bound,lo,nonneg]
  have z := (sum_eq_zero_iff_of_nonneg (fun l _ => fn i l)).mp
    ((sum_eq_zero_iff_of_nonneg hn).mp eq' i (mem_univ _)) j (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
  exact (mul_eq_zero.mp z).resolve_left (mul_pos (hw i) (hw j)).ne'
