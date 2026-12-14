import AFTD.Prelude
import AFTD.Kb.Physics.CradlePoleComparison
import AFTD.Kb.Physics.PerfectCradleWindowLogDeficit
import AFTD.Kb.Physics.PerfectCradleQuadraticLogDeficit
import AFTD.Kb.Physics.CradleRoundingMonotoneCorrection
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFromSpectralCuts
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleBalancedPoleParameter
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainLowModePhaseBound
import AFTD.Kb.Physics.PerfectCradleSquareRootGapBudget
import AFTD.Kb.Physics.PerfectCradleArithmeticGeometricBound
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.CradlePoleFrequencyRounding
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainArithmeticGeometricComparison
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.Rate

/-!
# perfect_cradle_quartic_log_deficit

Topic: classical_mechanics   Node: 67b8bb34ff94

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. The paper gives the inverse construction. AFTD previously required N ≤ DL in its length-dependent dispersion estimate. The present construction allows N ≤ D²L, keeping DN ≤ L³.

Let n ≥ 1, D ≥ 3 odd, L ≥ 1 be integers and N = n+1. Suppose N ≤ D²L and DN ≤ L³. There exists a reflection-symmetric positive free chain with N masses and n springs whose nonnegative frequencies have successive odd integer gaps at most D. With cᵢ = 1/kᵢ, the logarithm of (mean m)ᴺ(mean c)ⁿ/(∏ᵢmᵢ ∏ᵢcᵢ) is at most 10⁴⁵L/D².
-/

namespace CradlePole
open CradleWindow
open Finset CradleWave
open CradleCuts hiding P
noncomputable section
variable {n L D : ℕ} {x m : Vec n} {k : Fin n → ℝ}
theorem improve (V : Spectral x m k) (hn : 0 < n) (hd : 16384 ≤ D)
    (pl : 0 < L) (ln : L ≤ n) (hl : 10240*((n:ℝ)+1) ≤ (D:ℝ)^2*L)
    (hx : StrictMono x) (h0 : x 0 = 0)
    (θ : Vec n) (ht : ∀ j, x j = 2-2*Real.cos (θ j)) (hu : ∀ j, x j < 4)
    (hc : ∀ j, 1/2 ≤ phase V θ j)
    (he : ∀ j, (1 - phase V θ j) * (4 - x j) ≤ 2048/(D:ℝ)^2)
    (low : ∀ j, (1 - phase V θ j) * (4 - x j) ≤
       (32768/(D:ℝ)^2)*((L:ℝ)^2*x j)) :
    P x + R m k ≤ ((n:ℝ)+1)^2 + 610000 * ((n:ℝ)+1)*L / D^2 := by
  let N := (n:ℝ)+1
  have pd : (16384:ℝ) ≤ D := by exact_mod_cast hd
  have dp : 0 < (D:ℝ) := by linarith
  have pn : 0 < N := by unfold N; positivity
  have dl : 0 < (L:ℝ) := by exact_mod_cast pl
  have er : 2048 / (D:ℝ)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have c := weighted V hn hx h0 θ ht hu hc (by positivity) er he
  have d : P x + R m k ≤ 2*N^2 :=
    c.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have dr : R m k ≤ 2*N^2 := by linarith [pp hx h0]
  have ls := coarse V hn hx h0 c
  have u : 2560*((n:ℝ)+1)/D^2 ≤ (L:ℝ)/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl]
  have st := estimate V hx h0 pl ln
    (by linarith [loss_nonneg hn (fun i => inv_pos.mpr (V.hk i))])
    (by linarith [loss_nonneg (show 0 < n+1 by omega) V.hm]) dr
  have ht' := high V hn hx h0 θ ht hu hc
  have ph : P x ≤ 3*L*N := by
    refine (product_ceiling V hn hx h0 _ c).trans ?_
    change 2*N*(1+2048/(D:ℝ)^2*N) ≤ _
    have b : 2048/(D:ℝ)^2*N ≤ L/4 := by
      rw [div_mul_eq_mul_div]
      change 2560*N/D^2 ≤ _ at u
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) u
    have ol : (1:ℝ) ≤ L := by exact_mod_cast pl
    linarith only [mul_le_mul_of_nonneg_right b pn.le,mul_le_mul_of_nonneg_right ol pn.le,pn]
  have term (j) : 2 * w V j * (1-phase V θ j) / x j ≤
      (17408/(D:ℝ)^2)*(w V j/(1/(L:ℝ)^2+x j) + w V j/(4-x j)) := by
    have p := wp V j
    have r : 0 < 4-x j := sub_pos.mpr (hu j)
    by_cases hj : j = 0
    · subst j; rw [h0];simp only [div_zero];positivity
    have q : 0 < x j := h0 ▸ hx (Fin.pos_of_ne_zero hj)
    have a : (1-phase V θ j)*(4-x j)*D^2 ≤ 2048 := (le_div_iff₀ (by positivity)).mp (he j)
    have b := low j
    field_simp at b
    have h := mul_le_mul_of_nonneg_right a (show 0 ≤ (L:ℝ)^2*x j by positivity)
    field_simp
    linarith only [b,h,q]
  have z := sum_le_sum (s := univ) fun j _ => term j
  rw [←identity V hn hx h0 θ ht,←mul_sum,sum_add_distrib] at z
  have f : (∑ j, w V j/(1/(L:ℝ)^2+x j)) + (∑ j, w V j/(4-x j)) ≤ 35*L*N := by
    change _ ≤ 32*L*N at st
    linarith
  have h := z.trans (mul_le_mul_of_nonneg_left f (by positivity))
  change P x + R m k - N^2 ≤ _ at h
  change P x + R m k ≤ N^2 + 610000*N*L/D^2
  field_simp at h ⊢
  linarith only [h,mul_pos pn dl]


end
end CradlePole
namespace CradlePole
open CradleWindow
open Finset CradleWave
open CradleCuts hiding P
open CradleMean
noncomputable section
variable {n N L D : ℕ}
theorem fine_approx {x m : Vec n} {k : Fin n → ℝ} (V : Spectral x m k) (hn : 1 ≤ n) (hd : 16384 ≤ D)
    (pl : 0 < L) (ln : L ≤ n) (hl : 10240*((n:ℝ)+1) ≤ (D:ℝ)^2*L)
    (hL : (D:ℝ)*((n+1:ℕ):ℝ) ≤ (L:ℝ)^3)
    (hx : StrictMono x) (h0 : x 0 = 0) (u : Vec n)
    (ub : ∀ j, 0 ≤ u j ∧ u j < 1) (xx : ∀ j, x j = (2*u j)^2)
    (bound : ∀ i, u i ≤ i.val*t (n+1) ∧
        (1-8/((D:ℝ)*((n+1:ℕ):ℝ)))*Real.sin (i.val*t (n+1)) ≤ u i)
    (ap : ∀ i, u i = Real.sin (i.val * t (n+1)) ∨
        (32*((n+1:ℕ):ℝ) ≤ D*(((n+1:ℕ):ℝ)-i.val) ∧
        |u i - Real.sin (i.val * t (n+1))| ≤ 2*t (n+1) / D)) :
    P x + R m k ≤ ((n:ℝ)+1)^2 + 610000*((n:ℝ)+1)*L/D^2 := by
  have hd0 : 128 ≤ D := by omega
  let a := fun i => Real.arcsin (u i)
  let θ := fun i => 2*a i
  have pd : (128:ℝ) ≤ D := by exact_mod_cast hd0
  have pos : 0 < (D:ℝ) := by linarith
  have b (i) : Real.sin (a i) = u i :=
    Real.sin_arcsin (by linarith [(ub i).1]) (ub i).2.le
  have e (i) : x i = 2-2*Real.cos (θ i) := by
    rw [xx]
    unfold θ
    rw [Real.cos_two_mul_eq_one_sub,b]; ring
  have r (i) : 1/2 ≤ phase V θ i ∧
      (1-phase V θ i)*(4-x i) ≤ 2048/(D:ℝ)^2 ∧
      (1-phase V θ i)*(4-x i) ≤ (32768/(D:ℝ)^2)*((L:ℝ)^2*x i) := by
    have w : phase V θ i =
        Real.cos (2*((n+1:ℕ):ℝ)*(a i - i.val * t (n+1))) := by
      rw [phase,parity V hx,C]
      have z : 0 < ((n+1:ℕ):ℝ) := by positivity
      rw [show 2*((n+1:ℕ):ℝ)*(a i - i.val * t (n+1)) =
          ((n+1:ℕ):ℝ)*θ i - i.val*Real.pi by unfold θ t;field_simp,
        Real.cos_sub,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi]
      ring
    have r := phase_bound (show 0 < n+1 by omega) hd0 i.isLt (a i)
      (Real.arcsin_nonneg.mpr (ub i).1) (Real.arcsin_lt_pi_div_two.mpr (ub i).2)
      (by
        rcases ap i with q|q
        · left
          obtain ⟨l,h,_⟩ := angle i.isLt
          unfold a
          rw [q,Real.arcsin_sin (by linarith [Real.pi_pos]) h.le]
        · right; rw [b]; exact q)
    have lo := low_phase i.isLt pl hd0 hL (a i)
      (Real.arcsin_nonneg.mpr (ub i).1) (Real.arcsin_lt_pi_div_two.mpr (ub i).2)
      (by rw [b]; exact (bound i).1) (by rw [b]; exact (bound i).2)
      (by
        rw [b]
        rcases ap i with q|q
        · rw [q,sub_self,abs_zero]
          have u := tp (show 0 < n+1 by omega)
          positivity
        · exact q.2)
    rw [b] at r lo
    rw [w,xx]
    exact ⟨r.1,r.2,lo⟩
  refine improve V hn hd pl ln hl hx h0 θ e (fun i => ?_)
    (fun i => (r i).1) (fun i => (r i).2.1) (fun i => (r i).2.2)
  nlinarith [(ub i).1,(ub i).2,xx i]

end
end CradlePole
namespace CradlePole
theorem fine_scalar {n D L : ℕ} (hn : 0 < n) {S T Q P₁ P₂ U A : ℝ}
    (ps : 0 < S) (pt : 0 < T) (p₁ : 0 < P₁) (p₂ : 0 < P₂) (pa : 0 < A)
    (ident : Q*P₁ = S) (lo : A*(S*T) ≤ U)
    (hi : P₁ ≤ (A^n*P₂)*Real.exp (10^33*(L:ℝ)/D^2))
    (est : P₂ + U ≤ ((n:ℝ)+1)^2 + 610000*((n:ℝ)+1)*L/D^2) :
    (S/((n:ℝ)+1))^(n+1) * (T/n)^n ≤
      Real.exp ((10^33+610000)*(L:ℝ)/D^2) * Q := by
  let N := (n:ℝ)+1
  let d := Real.exp (10^33*(L:ℝ)/D^2)
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pN : 0 < N := by unfold N; positivity
  have pu : 0 < U := (mul_pos pa (mul_pos ps pt)).trans_le lo
  have pd : 0 < d := by unfold d; positivity
  have l : P₂ / N * (U/(N*n))^n * d ≤ Real.exp ((10^33+610000)*(L:ℝ)/D^2) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,Real.log_mul
        (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow,show Real.log d = _ from Real.log_exp _]
    push_cast
    have a := Real.log_le_sub_one_of_pos (div_pos p₂ pN)
    have b := Real.log_le_sub_one_of_pos (div_pos pu (mul_pos pN pn))
    have eq : (P₂ / N - 1) + n * (U / (N*n) - 1) = (P₂+U)/N - N := by
      field_simp
      unfold N
      ring
    have f : (P₂+U)/N ≤ N+610000*L/D^2 := by
      rw [div_le_iff₀ pN]
      exact est.trans_eq (by unfold N;ring)
    calc
      _ ≤ (P₂+U)/N-N + 10^33*L/D^2 := by
        linarith only [eq,a,mul_le_mul_of_nonneg_left b pn.le]
      _ ≤ N+610000*L/D^2-N + 10^33*L/D^2 := by linarith
      _ = _ := by ring
  have v : S*T ≤ U/A := (le_div_iff₀ pa).mpr (by rwa [mul_comm])
  apply (mul_le_mul_iff_left₀ p₁).mp
  calc
    _ = (S*T)^n*P₁*(S/(N^(n+1)*(n:ℝ)^n)) := by
      change (S/N)^(n+1)*(T/n)^n*P₁ = _
      rw [pow_succ,div_pow,mul_pow,div_pow,pow_succ]
      field_simp
    _ ≤ (U/A)^n*(A^n*P₂*d)*(S/(N^(n+1)*(n:ℝ)^n)) := by
      change P₁ ≤ A^n*P₂*d at hi
      gcongr
    _ = (P₂ / N * (U/(N*n))^n * d) * S := by
      rw [div_pow,div_pow,mul_pow,pow_succ]
      field_simp <;> ring
    _ ≤ _ := by rw [mul_assoc _ Q P₁,ident]; exact mul_le_mul_of_nonneg_right l ps.le

end CradlePole

namespace CradlePole
open Finset CradleWave
open CradleCuts hiding P
noncomputable section
variable {n K D L : ℕ}

theorem budget (kp : 0 < K) (pl : 0 < L) (kl : K ≤ L)
    (hl : 10240*((n:ℝ)+1) ≤ (K:ℝ)^2*L)
    {b : ℝ} (p : Param (width K) b) :
    width K+2*n*b+200/K ≤ 10^33*(L:ℝ)/K^2 := by
  have a : (K:ℝ) ≤ L := by exact_mod_cast kl
  have v : (1:ℝ) ≤ L := by exact_mod_cast pl
  have q : 0 < (K:ℝ) := by exact_mod_cast kp
  have e := mul_le_mul_of_nonneg_left p.cap (show 0 ≤ 2*(n:ℝ) by positivity)
  refine le_trans (add_le_add (add_le_add le_rfl e) le_rfl) ?_
  unfold width
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_right a (sq_nonneg (K:ℝ)),
    mul_le_mul_of_nonneg_right v (sq_nonneg (K:ℝ)),sq_nonneg (K:ℝ),
    show 0 ≤ (K:ℝ)^2*L by positivity]

theorem bound (hn : 1 ≤ n) (odd : Odd D) (large : 10^12 ≤ K)
    (lo : 16*K ≤ D) (up : D ≤ 32*K)
    (pl : 0 < L) (kl : K ≤ L) (ln : L ≤ n)
    (hl : 10240*((n:ℝ)+1) ≤ (K:ℝ)^2*L)
    (hL : (K:ℝ)*((n+1:ℕ):ℝ) ≤ (L:ℝ)^3) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      ((∑ i, m i) / ((n:ℝ)+1))^(n+1) * ((∑ i, (k i)⁻¹)/n)^n ≤
        Real.exp ((10^33+610000)*(L:ℝ)/K^2) * ((∏ i, m i) * ∏ i, (k i)⁻¹) := by
  obtain ⟨G,b,p,ub,lb⟩ := cradle_balanced_pole_parameter (by omega : K ≤ n+1) large odd lo up
  obtain ⟨W⟩ := cradle_pole_frequency_rounding G p
  let x := fun i => W.f i^2
  let y := fun i => 4*W.y i
  have hx : StrictMono x :=
    fun i j ij => (sq_lt_sq₀ (W.fp i) (W.fp j)).mpr (W.mf ij)
  have hy : StrictMono y :=
    fun i j ij => mul_lt_mul_of_pos_left (W.my ij) (by norm_num)
  have x0 : x 0 = 0 := by simp [x,W.init]
  have y0 : y 0 = 0 := by
    have a := (W.bounds 0).1
    simp [jt] at a
    simp [y,Sample.y,le_antisymm a (W.unit 0).1]
  obtain ⟨m,k,a,c,d,e,f⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum x x0 hx⟩
  refine ⟨m,k,⟨a,c,d,e,W.f,W.init,f,W.gaps⟩,?_⟩
  obtain ⟨V⟩ := CradleCuts.makeSpectral x0 hx.injective a c d e f
  obtain ⟨ma,ka,ha,hb,hc,hd',he⟩ : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev=m i) ∧ (∀ i, k i.rev=k i) ∧
      ∀ j, (spring_chain_stiffness k - y j • Matrix.diagonal m).det = 0 :=
    ⟨_,_,CradleCuts.spectrum y y0 hy⟩
  obtain ⟨U⟩ := CradleCuts.makeSpectral y0 hy.injective ha hb hc hd' he
  obtain ⟨v,w⟩ := cradle_pole_comparison p W ub lb V U
  have z : P y + R ma ka ≤ ((n:ℝ)+1)^2 + 610000*((n:ℝ)+1)*L/K^2 := by
    refine fine_approx U hn G.big pl ln hl hL hy y0 W.u W.unit
      (fun i => by unfold y Sample.y;ring) W.bounds ?_
    intro i
    rcases le_total G.a i with q|q
    · exact Or.inl (W.tail i q).1
    right
    have ip : (i.val:ℝ) ≤ G.a.val := by exact_mod_cast (show i.val ≤ G.a.val from q)
    refine ⟨G.cut.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)),(W.near i).trans ?_⟩
    have t := tp (show 0 < n+1 by omega)
    have l : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
    have u : 0 < (D:ℝ) := by exact_mod_cast odd.pos
    unfold rate
    field_simp
    linarith [G.wide]
  have w' : P x ≤ (W.S^2/4)^n*P y*Real.exp (10^33*(L:ℝ)/K^2) :=
    w.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (budget (by omega) pl kl hl p))
      (mul_nonneg (by positivity) (pp hy y0).le))
  have pk : 0 < ∏ i, k i := prod_pos (fun i _ => c i)
  have ps := W.pos
  have : NeZero n := ⟨by omega⟩
  refine fine_scalar hn (sum_pos (fun i _ => a i) univ_nonempty)
    (sum_pos (fun i _ => inv_pos.mpr (c i)) univ_nonempty)
    (pp hx x0) (pp hy y0) (by positivity) ?_ v w' z
  rw [prod_inv_distrib,P,mul_right_comm,←CradleMean.determinant V x0,
    mul_assoc,mul_inv_cancel₀ pk.ne',mul_one]

end
end CradlePole

theorem perfect_cradle_quartic_log_deficit(n D L : ℕ) (hn : 1 ≤ n)
    (odd : Odd D) (hd : 3 ≤ D)
    (pl : 0 < L) (hl : n+1 ≤ D^2*L) (hL : D*(n+1) ≤ L^3) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      ((∑ i, m i) / ((n:ℝ)+1))^(n+1) * ((∑ i, (k i)⁻¹)/n)^n ≤
        Real.exp (10^45*(L:ℝ)/D^2) * ((∏ i, m i) * ∏ i, (k i)⁻¹) := by
  have aux : ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ) (c : ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧ c ≤ 10^45*(L:ℝ)/D^2 ∧
      ((∑ i, m i) / ((n:ℝ)+1))^(n+1) * ((∑ i, (k i)⁻¹)/n)^n ≤
        Real.exp c * ((∏ i, m i) * ∏ i, (k i)⁻¹) := by
    have pd : 0 < (D:ℝ) := by exact_mod_cast odd.pos
    have u := Nat.cast_nonneg (α:=ℝ) L
    by_cases small : D < 16384
    · obtain ⟨m,k,h,e⟩ := perfect_cradle_arithmetic_geometric_bound n D hn odd hd
      have l : (3:ℝ) ≤ D := by exact_mod_cast hd
      have du : (D:ℝ) < 16384 := by exact_mod_cast small
      have b : (4+8*Real.log (1+D))/D ≤ 10 := by
        rw [div_le_iff₀ pd]
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+D)]
      have a : 0 ≤ 1+(4+8*Real.log (1+D))/D := by
        have := Real.log_nonneg (show (1:ℝ) ≤ 1+D by linarith)
        positivity
      have f := pow_le_pow_left₀ a (show 1+(4+8*Real.log (1+D))/D ≤ Real.exp 10 by
        linarith [Real.add_one_le_exp 10]) (2*n)
      rw [←Real.exp_nat_mul] at f
      have r : 0 ≤ ((∏ i, m i) * ∏ i, (k i)⁻¹) :=
        mul_nonneg (Finset.prod_nonneg fun i _ => (h.1 i).le)
          (Finset.prod_nonneg fun i _ => (inv_pos.mpr (h.2.1 i)).le)
      refine ⟨m,k,_,h,?_,e.trans (mul_le_mul_of_nonneg_right f r)⟩
      rw [le_div_iff₀ (by positivity)]
      push_cast
      have s := pow_le_pow_left₀ pd.le du.le 2
      have v : (n:ℝ)+1 ≤ D^2*L := by exact_mod_cast hl
      have w := mul_le_mul_of_nonneg_right s u
      linarith only [v,w,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) n),u]
    by_cases mid : D < 10^15
    · have q : n+1 ≤ D*(D*L) := by rwa [←mul_assoc,←sq]
      have kl : L ≤ D*L := Nat.le_mul_of_pos_left _ odd.pos
      obtain ⟨m,k,h,e⟩ := perfect_cradle_window_log_deficit n D (D*L) hn odd
        (by omega) (by omega) q (hL.trans (Nat.pow_le_pow_left kl 3))
      refine ⟨m,k,_,h,div_le_div_of_nonneg_right ?_ (sq_nonneg _),e⟩
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (show (D:ℝ) ≤ 10^15 by exact_mod_cast mid.le) u,u]
    by_cases q : n+1 ≤ D*L
    · obtain ⟨m,k,h,e⟩ := perfect_cradle_window_log_deficit n D L hn odd (by omega) pl q hL
      exact ⟨m,k,_,h,div_le_div_of_nonneg_right (by linarith) (sq_nonneg _),e⟩
    let K := D/16
    let M := 10^8*L
    have lo : 16*K ≤ D := by unfold K;omega
    have up : D ≤ 32*K := by unfold K;omega
    have large : 10^12 ≤ K := by unfold K;omega
    have pl' : 0 < M := by unfold M;positivity
    have id : (M:ℝ) = 10^8*(L:ℝ) := by unfold M;push_cast;norm_num
    by_cases e : n+1 ≤ M
    · obtain ⟨m,k,h,f⟩ := perfect_cradle_quadratic_log_deficit n D hn odd (by omega)
      have c : (n:ℝ)+1 ≤ M := by exact_mod_cast e
      exact ⟨m,k,_,h,div_le_div_of_nonneg_right (by linarith) (sq_nonneg _),f⟩
    have DL : D ≤ L := by
      by_contra! l
      have a : D*(D*L) < D*(n+1) := Nat.mul_lt_mul_of_pos_left (not_le.mp q) odd.pos
      have c : L*L*L ≤ D*D*L := Nat.mul_le_mul_right L (Nat.mul_le_mul l.le l.le)
      rw [←mul_assoc] at a
      rw [show L^3 = L*L*L by ring] at hL
      omega
    have km : K ≤ M := by unfold M;omega
    have l : (D:ℝ) ≤ 32*K := by exact_mod_cast up
    have kl : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
    have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pd.le l 2) u
    have a : 10240*((n:ℝ)+1) ≤ (K:ℝ)^2*M := by
      rw [id]
      have b : (n:ℝ)+1 ≤ D^2*L := by exact_mod_cast hl
      linarith only [v,b,show 0 ≤ (K:ℝ)^2*L by positivity]
    have c : K*(n+1) ≤ M^3 :=
      (Nat.mul_le_mul_right _ (show K ≤ D by omega)).trans
        (hL.trans (Nat.pow_le_pow_left (show L ≤ M by unfold M;omega) _))
    obtain ⟨m,k,h,f⟩ := CradlePole.bound hn odd large lo up pl' km (by omega) a (by exact_mod_cast c)
    refine ⟨m,k,_,h,?_,f⟩
    rw [id,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [v,show 0 ≤ (K:ℝ)^2*L by positivity]
  obtain ⟨m,k,c,h,l,e⟩ := aux
  have b : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => h.1 i)
  have a : 0 < ∏ i, (k i)⁻¹ := Finset.prod_pos (fun i _ => inv_pos.mpr (h.2.1 i))
  exact ⟨m,k,h,e.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr l) (mul_pos b a).le)⟩
