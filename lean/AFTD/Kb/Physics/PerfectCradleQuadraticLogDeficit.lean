import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.CradleRoundingMonotoneCorrection
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# perfect_cradle_quadratic_log_deficit

Topic: classical_mechanics   Node: 499def0d805e

Provenance: original. Related work: AFTD partial result for OP-3551, proposed here on arXiv:2008.01685, Sections III–V. That paper reconstructs a symmetric free chain for prescribed odd gaps. A perturbation strategy for spin couplings appears in arXiv:0903.4274, p. 5. The earlier AFTD comparison gives an exponent of order N log(D)/D in the product estimate. Here the exponent is of order N/D² uniformly in the length. An aggregate bound alone allows exceptional components for long chains.

For every natural number n ≥ 1 and odd natural number D ≥ 128, there exist n+1 positive masses m and n positive spring constants k forming a reflection-symmetric free chain whose frequencies start at zero and have odd integer gaps at most D. With cᵢ = 1/kᵢ and arithmetic means denoted by bars, (bar m)^(n+1) (bar c)^n ≤ exp(2560(n+1)/D²) (∏ᵢ mᵢ)(∏ᵢ cᵢ).
-/

namespace CradleWave
open CradleCuts Finset
noncomputable section
variable {n D : ℕ} {x m : Vec n} {k : Fin n → ℝ}

theorem approx (V : Spectral x m k) (hn : 1 ≤ n) (hd : 128 ≤ D)
    (hx : StrictMono x) (h0 : x 0 = 0) (u : Vec n)
    (ub : ∀ j, 0 ≤ u j ∧ u j < 1) (xx : ∀ j, x j = (2*u j)^2)
    (ap : ∀ i, u i = Real.sin (i.val * t (n+1)) ∨
        (32*((n+1:ℕ):ℝ) ≤ D*(((n+1:ℕ):ℝ)-i.val) ∧
        |u i - Real.sin (i.val * t (n+1))| ≤ 2*t (n+1) / D)) :
    P x + R m k ≤ (1 + 2048/(D:ℝ)^2)*((n:ℝ)+1)^2 := by
  let a := fun i => Real.arcsin (u i)
  let θ := fun i => 2*a i
  have pd : (128:ℝ) ≤ D := by exact_mod_cast hd
  have pos : 0 < (D:ℝ) := by linarith
  have b (i) : Real.sin (a i) = u i :=
    Real.sin_arcsin (by linarith [(ub i).1]) (ub i).2.le
  have e (i) : x i = 2-2*Real.cos (θ i) := by
    rw [xx]
    unfold θ
    rw [Real.cos_two_mul_eq_one_sub,b]; ring
  have r (i) : 1/2 ≤ phase V θ i ∧
      (1-phase V θ i)*(4-x i) ≤ 2048/(D:ℝ)^2 := by
    have w : phase V θ i =
        Real.cos (2*((n+1:ℕ):ℝ)*(a i - i.val * t (n+1))) := by
      rw [phase,parity V hx,C]
      have z : 0 < ((n+1:ℕ):ℝ) := by positivity
      rw [show 2*((n+1:ℕ):ℝ)*(a i - i.val * t (n+1)) =
          ((n+1:ℕ):ℝ)*θ i - i.val*Real.pi by unfold θ t;field_simp,
        Real.cos_sub,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi]
      ring
    have r := phase_bound (show 0 < n+1 by omega) hd i.isLt (a i)
      (Real.arcsin_nonneg.mpr (ub i).1) (Real.arcsin_lt_pi_div_two.mpr (ub i).2)
      (by
        rcases ap i with q|q
        · left
          obtain ⟨l,h,_⟩ := angle i.isLt
          unfold a
          rw [q,Real.arcsin_sin (by linarith [Real.pi_pos]) h.le]
        · right; rw [b]; exact q)
    rw [b] at r
    rwa [w,xx]
  refine spring_chain_spectral_phase_bound V hn hx h0 θ e (fun i => ?_) (fun i => (r i).1)
    (by positivity) ?_ (fun i => (r i).2)
  · nlinarith [(ub i).1,(ub i).2,xx i]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem scalar {n : ℕ} (hn : 0 < n) {S T Q P₁ P₂ U A : ℝ}
    (ps : 0 < S) (pt : 0 < T) (p₁ : 0 < P₁) (p₂ : 0 < P₂) (pa : 0 < A)
    (ident : Q*P₁ = S) (lo : A*(S*T) ≤ U)
    (hi : P₁ ≤ (A*(1+256/(D:ℝ)^2)^2)^n * P₂)
    (est : P₂ + U ≤ (1+2048/(D:ℝ)^2)*((n:ℝ)+1)^2) :
    (S/((n:ℝ)+1))^(n+1) * (T/n)^n ≤
      Real.exp (2560*((n:ℝ)+1)/D^2) * Q := by
  let N := (n:ℝ)+1
  let d := 1+256/(D:ℝ)^2
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pN : 0 < N := by unfold N; positivity
  have pu : 0 < U := (mul_pos pa (mul_pos ps pt)).trans_le lo
  have pd : 0 < d := by unfold d; positivity
  have l : P₂ / N * (U/(N*n))^n * d^(2*n) ≤ Real.exp (2560*N/D^2) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_mul
        (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_pow]
    push_cast
    have a := Real.log_le_sub_one_of_pos (div_pos p₂ pN)
    have b := Real.log_le_sub_one_of_pos (div_pos pu (mul_pos pN pn))
    have c := Real.log_le_sub_one_of_pos pd
    have e : 0 ≤ 256/(D:ℝ)^2 := by positivity
    have eq : (P₂ / N - 1) + n * (U / (N*n) - 1) = (P₂+U)/N - N := by
      field_simp
      unfold N
      ring
    have f : (P₂+U)/N ≤ (1+2048/(D:ℝ)^2)*N := by
      rw [div_le_iff₀ pN]
      exact est.trans_eq (by unfold N;ring)
    have q : Real.log d ≤ 256/(D:ℝ)^2 := by unfold d at c ⊢;linarith
    have g : 2*(n:ℝ)*Real.log d ≤ 2*N*(256/(D:ℝ)^2) := by
      exact (mul_le_mul_of_nonneg_left q (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by unfold N;linarith) e)
    calc
      _ ≤ (P₂+U)/N-N + 2*N*(256/(D:ℝ)^2) := by
        linarith only [eq,a,mul_le_mul_of_nonneg_left b pn.le,g]
      _ ≤ (1+2048/(D:ℝ)^2)*N-N + 2*N*(256/(D:ℝ)^2) := by linarith
      _ = _ := by ring
  have v : S*T ≤ U/A := (le_div_iff₀ pa).mpr (by rwa [mul_comm])
  apply (mul_le_mul_iff_left₀ p₁).mp
  calc
    _ = (S*T)^n*P₁*(S/(N^(n+1)*(n:ℝ)^n)) := by
      change (S/N)^(n+1)*(T/n)^n*P₁ = _
      rw [pow_succ,div_pow,mul_pow,div_pow,pow_succ]
      field_simp
    _ ≤ (U/A)^n*((A*d^2)^n*P₂)*(S/(N^(n+1)*(n:ℝ)^n)) := by
      change P₁ ≤ (A*d^2)^n*P₂ at hi
      gcongr
    _ = (P₂ / N * (U/(N*n))^n * d^(2*n)) * S := by
      rw [div_pow,div_pow,mul_pow,mul_pow,pow_succ,pow_mul]
      field_simp
      ring
    _ ≤ _ := by rw [mul_assoc _ Q P₁,ident]; exact mul_le_mul_of_nonneg_right l ps.le


end
end CradleWave

theorem perfect_cradle_quadratic_log_deficit (n D : ℕ) (hn : 1 ≤ n)
    (odd : Odd D) (hd : 128 ≤ D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      ((∑ i, m i) / ((n:ℝ)+1))^(n+1) * ((∑ i, (k i)⁻¹)/n)^n ≤
        Real.exp (2560*((n:ℝ)+1)/D^2) * ((∏ i, m i) * ∏ i, (k i)⁻¹) := by
  obtain ⟨f,u,ρ,S,ps,h0,g,us,ub,rh,rb,eq,ap⟩ := cradle_rounding_monotone_correction n D hn hd odd
  let x := fun j => (f j)^2
  let y := fun j => (2*u j)^2
  have rp (i) : 0 < ρ i := lt_of_lt_of_le zero_lt_one (rb i).1
  have x0 : x 0 = 0 := by simp [x,h0]
  have y0 : y 0 = 0 := by
    have e := eq 0
    rw [h0] at e
    have v := (mul_eq_zero.mp e.symm).resolve_left (mul_pos (rp _) ps).ne'
    simp [y,v]
  have hy : StrictMono y := by
    intro i j h
    exact (sq_lt_sq₀ (mul_nonneg (by norm_num) (ub i).1)
      (mul_nonneg (by norm_num) (ub j).1)).mpr (mul_lt_mul_of_pos_left (us h) (by norm_num))
  have fp (i) : 0 ≤ f i := (eq i).symm ▸
    mul_nonneg (mul_pos (rp i) ps).le (mul_nonneg (by norm_num) (ub i).1)
  have hx : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain ⟨a,b,_,e⟩ := g i
    exact (sq_lt_sq₀ (fp _) (fp _)).mpr (sub_pos.mp (e.symm ▸ Nat.cast_pos.mpr b.pos))
  obtain ⟨m,k,a,b,c,d,e⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum x x0 hx⟩
  refine ⟨m,k,⟨a,b,c,d,f,h0,e,g⟩,?_⟩
  obtain ⟨V⟩ := CradleCuts.makeSpectral x0 hx.injective a b c d e
  obtain ⟨ma,ka,ha,hb,hc,hd',he⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - y j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum y y0 hy⟩
  obtain ⟨W⟩ := CradleCuts.makeSpectral y0 hy.injective ha hb hc hd' he
  have rel (i) : x i = S^2*(ρ i)^2*y i := by unfold x y; rw [eq];ring
  have yp (i) : 0 ≤ y i := sq_nonneg _
  have low (i) : S^2*y i ≤ x i := by
    rw [rel]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg S)
      (one_le_pow₀ (rb i).1)) (yp i)
  have mon (i j) (h : i < j) : x i*y j ≤ x j*y i := by
    rw [rel,rel,mul_right_comm _ (y j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp i).le (rh h.le) 2) (sq_nonneg _))
      (yp i)) (yp j)
  have up (i) : x i ≤ S^2*(1+256/(D:ℝ)^2)^2*y i := by
    rw [rel]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rp i).le (rb i).2 2) (sq_nonneg _)) (yp i)
  have z := CradleWave.approx W hn hd hy y0 u ub (fun _ => rfl) ap
  have l := CradleMean.compliance_le V W x0 hx y0 hy mon (S^2) (by positivity) low
  have h := CradleMean.bound_product hx x0 _ up
  have pk : 0 < ∏ i, k i := Finset.prod_pos (fun i _ => b i)
  have : NeZero n := ⟨by omega⟩
  refine CradleWave.scalar hn (Finset.sum_pos (fun i _ => a i) Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ => inv_pos.mpr (b i)) Finset.univ_nonempty)
    (CradleWave.pp hx x0) (CradleWave.pp hy y0) (sq_pos_of_pos ps) ?_ l h z
  rw [Finset.prod_inv_distrib,CradleWave.P,mul_right_comm,←CradleMean.determinant V x0,
    mul_assoc,mul_inv_cancel₀ pk.ne',mul_one]
