import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleQuadraticLogDeficit
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Tcs.C

/-!
# perfect_cradle_square_root_gap_budget

Topic: classical_mechanics   Node: 5e322cdb4ce3

Provenance: original. Related work: AFTD partial result for OP-3551, proposed here on arXiv:2008.01685, Sections III–V. That paper supplies odd-gap reconstruction. Related spin-chain perturbations in arXiv:0903.4274, p. 5 and arXiv:quant-ph/0501007 use a different objective. Earlier AFTD linear-budget control gives the stronger rate O(1/D) when D ≥ 10¹³N. The present estimate covers lengths up to D²/65536 at a weaker rate. Uniform O(1/D) control at arbitrary length remains open.

For every natural number n ≥ 1 and odd natural number D satisfying 256√(n+1) ≤ D, there exist n+1 positive masses m and n positive spring constants k forming a reflection-symmetric free chain whose frequencies start at zero and have odd integer gaps at most D. The maximum of the largest-to-smallest mass ratio and the largest-to-smallest spring constant ratio is at most 1 + 416√(n+1)/D.
-/

namespace CradleWave
open Finset
noncomputable section

variable {r n : ℕ}
def avg (f : Fin r → ℝ) := (∑ i, f i) / r
def loss (f : Fin r → ℝ) := Real.log ((avg f)^r) - Real.log (∏ i, f i)

theorem mean_pos {f : Fin r → ℝ} (hr : 0 < r) (h : ∀ i, 0 < f i) : 0 < avg f := by
  have : NeZero r := ⟨hr.ne'⟩
  exact div_pos (sum_pos (fun i _ => h i) univ_nonempty) (Nat.cast_pos.mpr hr)

theorem dispersion {f : Fin r → ℝ} (hr : 0 < r) (h : ∀ i, 0 < f i) :
    (∑ i, (Real.sqrt (f i/avg f) - 1)^2) ≤ loss f := by
  have p := mean_pos hr h
  have a : ∑ i, f i / avg f = (r:ℝ) := by
    rw [←sum_div,div_eq_iff p.ne']
    unfold avg
    field_simp
  calc
    _ ≤ ∑ i, (f i/avg f - 1 - (Real.log (f i) - Real.log (avg f))) := by
      refine sum_le_sum fun i _ => ?_
      have u := div_pos (h i) p
      have v := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos u)
      rw [Real.log_sqrt u.le,Real.log_div (h i).ne' p.ne'] at v
      linarith [Real.sq_sqrt u.le]
    _ = _ := by
      unfold loss
      rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,Real.log_pow,
        Real.log_prod (fun i _ => (h i).ne'),a]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem loss_nonneg {f : Fin r → ℝ} (hr : 0 < r) (h : ∀ i, 0 < f i) :
    0 ≤ loss f := le_trans (sum_nonneg fun i _ => sq_nonneg _) (dispersion hr h)

theorem pair {f : Fin r → ℝ} (hr : 0 < r) (h : ∀ i, 0 < f i) {a : ℝ}
    (pa : 0 ≤ a) (ha : a ≤ 1/4) (l : loss f ≤ a^2) (i j : Fin r) :
    f i ≤ (1 + 8*a)*f j := by
  have p := mean_pos hr h
  have b (k) : |Real.sqrt (f k/avg f)-1| ≤ a := by
    apply le_of_sq_le_sq _ pa
    rw [sq_abs]
    exact (single_le_sum (f := fun z => (Real.sqrt (f z/avg f)-1)^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)).trans ((dispersion hr h).trans l)
  have u : f i/avg f ≤ (1+a)^2 := by
    rw [← Real.sq_sqrt (div_pos (h i) p).le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [(abs_le.mp (b i)).2]) _
  have v : (1-a)^2 ≤ f j/avg f := by
    rw [← Real.sq_sqrt (div_pos (h j) p).le]
    exact pow_le_pow_left₀ (by linarith) (by linarith [(abs_le.mp (b j)).1]) _
  have c : (1+a)^2 ≤ (1+8*a)*(1-a)^2 := by
    nlinarith [mul_nonneg pa (sq_nonneg a)]
  apply (div_le_div_iff_of_pos_right p).mp
  rw [mul_div_assoc]
  exact (u.trans c).trans (mul_le_mul_of_nonneg_left v (by positivity))

end
end CradleWave

theorem perfect_cradle_square_root_gap_budget (n D : ℕ) (hn : 1 ≤ n) (odd : Odd D)
    (hd : 256 * Real.sqrt ((n:ℝ)+1) ≤ D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1 + 416 * Real.sqrt ((n:ℝ)+1) / D := by
  let N := (n:ℝ)+1
  have pn : 0 < N := by unfold N; positivity
  have sn : 1 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) pn.le]
    unfold N; simp
  change 256 * Real.sqrt N ≤ D at hd
  have hd' : 128 ≤ D := by exact_mod_cast (show (128:ℝ) ≤ D by linarith)
  have pd : 0 < (D:ℝ) := by linarith
  obtain ⟨m,k,h,est⟩ := perfect_cradle_quadratic_log_deficit n D hn odd hd'
  refine ⟨m,k,h,?_⟩
  let c := fun i => (k i)⁻¹
  have hp : ∀ i, 0 < c i := fun i => inv_pos.mpr (h.2.1 i)
  have pm := CradleWave.mean_pos (show 0 < n+1 by omega) h.1
  have pc := CradleWave.mean_pos hn hp
  have z : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => h.1 i)
  have y : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hp i)
  let a := 52 * Real.sqrt N / D
  have pa : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ 1/4 := by unfold a; rw [div_le_iff₀ pd]; linarith
  have l : CradleWave.loss m + CradleWave.loss c ≤ a^2 := by
    have eq : CradleWave.avg m = (∑ i, m i)/((n:ℝ)+1) := by simp [CradleWave.avg]
    rw [←eq] at est
    change (CradleWave.avg m)^(n+1) * (CradleWave.avg c)^n ≤
      Real.exp (2560*N/D^2)*((∏ i, m i) * ∏ i, c i) at est
    have e := Real.log_le_log (by positivity) est
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul
        (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_mul z.ne' y.ne'] at e
    have b : 2560*N/D^2 ≤ a^2 := by
      unfold a
      rw [div_pow,mul_pow,Real.sq_sqrt pn.le]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    unfold CradleWave.loss
    linarith only [e,b]
  have q : 1+416 * Real.sqrt ((n:ℝ)+1) / D = 1+8*a := by unfold a N;ring
  rw [spring_chain_contrast_le_iff m k h.1 h.2.1,q]
  constructor
  · exact CradleWave.pair (by omega) h.1 pa ha (by linarith [CradleWave.loss_nonneg hn hp])
  · intro i j
    have b := CradleWave.pair hn hp pa ha
      (by linarith [CradleWave.loss_nonneg (show 0 < n+1 by omega) h.1]) j i
    unfold c at b
    have p := h.2.1 i
    have v := h.2.1 j
    field_simp at b
    linarith
