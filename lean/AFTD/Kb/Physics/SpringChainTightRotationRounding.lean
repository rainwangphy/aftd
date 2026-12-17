import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainTightPhaseIncrement
import AFTD.Kb.Physics.CradleThreeGapSparseRepairs
import AFTD.Kb.Physics.SpringChainQuadraticRotationRounding
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual

/-!
# spring_chain_tight_rotation_rounding

Topic: classical_mechanics   Node: ec0af7460202

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

In the tight quadratic setting with n≥10⁵⁰ and the tuned scale, take an initial list of labels 2k+r with frequencies at most n/10⁴². For centered representatives d of half the scaled frequency minus half the label modulo one, one can choose representatives v of magnitude at most 0.501. Their sum on every interval of length H is bounded by 10²⁵√H in magnitude. If the last frequency there is at most tn/100 with t≤10⁻²¹ and A(10¹⁹(1/n+t)+8t²H)≤1/√H, then at most 10²⁵√H representatives change and the histogram error for d in every subinterval of [−1/2,1/2) is at most 8000√H.
-/

namespace CradleTightLocal
open Finset Real CradleNarrow
noncomputable section
set_option maxHeartbeats 4200000

theorem cells8 {i j : ℕ} {d : ℕ → ℝ} (ij : i < j)
    (ran : ∀ k ∈ Ico i j, -1/2 ≤ d k ∧ d k < 1/2) (good : localGood d i j)
    (x y : ℝ) (hx : -1/2 ≤ x) (hy : x ≤ y) (hy' : y ≤ 1/2) :
    |(((Ico i j).filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
      (y-x)*((j-i:ℕ):ℝ)| ≤ 8000*Real.sqrt ((j-i:ℕ):ℝ) := by
  let W := fun z : ℝ => (if x ≤ z ∧ z < y then (1:ℝ) else 0)-(y-x)
  have sum (a b : ℕ) (f : ℕ → ℝ) :
      (∑ k ∈ Ico a b, W (f k)) =
      (((Ico a b).filter (fun k => x ≤ f k ∧ f k < y)).card:ℝ) -
      (y-x)*((b-a:ℕ):ℝ) := by
    simp only [W,sum_sub_distrib,sum_boole,sum_const,Nat.card_Ico,nsmul_eq_mul]
    ring
  have part (r : ℕ) (hr : r ∈ range 8) :
      |∑ k ∈ Ico (ix r i) (ix r j), W (d (8*k+r))| ≤ 1000*Real.sqrt ((j-i:ℕ):ℝ) := by
    rw [mem_range] at hr
    by_cases h : ix r i < ix r j
    swap
    · rw [Ico_eq_empty_of_le (le_of_not_gt h),sum_empty,abs_zero]
      positivity
    have le : ix r j-ix r i ≤ j-i := by unfold ix;omega
    have inside (k) (hk : k ∈ Ico (ix r i) (ix r j)) : 8*k+r ∈ Ico i j := by
      rw [mem_Ico] at hk ⊢;unfold ix at hk;omega
    rw [sum _ _ (fun k => d (8*k+r))]
    apply (CradleLocal.cells h (fun k hk => ran _ (inside k hk))
      (transferGood h le inside good) x y hx hy hy').trans
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast le)) (by norm_num)
  rw [←sum,splitSum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum part).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast;linarith

theorem align8 {n N : ℕ} {u : Fin (n+1) → ℝ}
    {F : ℕ → Fin (n+1)} {d : ℕ → ℝ} {r : ℕ} {s R A : ℝ}
    (pA : 0 < A) (tune : A = 1+(Real.sqrt 2-1)/8) (mult : s*Real.pi = A*R)
    (index : ∀ k < N, (F k).val = 2*k+r)
    (grid : ∀ k < N, ∃ l : ℤ, d k = (s*u (F k)-(F k).val)/2-l)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N)
    (err : ∀ k ∈ Ico i j, A*|R*(u (F k)-u (F i)) -
      Real.pi*(((F k).val:ℝ)-(F i).val)| ≤ 1/Real.sqrt ((j-i:ℕ):ℝ)) :
    localGood d i j := by
  refine ⟨(s*u (F i)-(F i).val)/2 - (i:ℝ)*(A-1),?_⟩
  intro k hk
  have hk' := mem_Ico.mp hk
  obtain ⟨l,hl⟩ := grid k (by omega)
  refine ⟨-l,?_⟩
  let δ := R*(u (F k)-u (F i))-Real.pi*(((F k).val:ℝ)-(F i).val)
  have he : d k-((s*u (F i)-(F i).val)/2-i*(A-1))-(k:ℝ)*((Real.sqrt 2-1)/8)-
      ((-l:ℤ):ℝ) = A*δ/(2*Real.pi) := by
    rw [hl,eq_div_iff (by positivity)]
    unfold δ
    rw [index k (by omega),index i (by omega)]
    push_cast
    rw [show (Real.sqrt 2-1)/8 = A-1 by linarith only [tune]]
    linear_combination (u (F k)-u (F i))*mult
  rw [he,abs_div,abs_mul,abs_of_pos pA,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans (err k hk)

end
end CradleTightLocal
open Finset
set_option maxHeartbeats 4000000

theorem spring_chain_tight_rotation_rounding {n N : ℕ} {B : ℝ} {b m : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b m)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => m i.val^2)
      (fun i => (CradleSegment.edge b m i.val)^2))
    (F : ℕ → Fin (n+1)) (r : ℕ) (index : ∀ k < N, (F k).val = 2*k+r)
    (deep : ∀ k < N, u (F k) ≤ (n:ℝ)/10^42)
    (A s : ℝ) (tune : A = 1+(Real.sqrt 2-1)/8)
    (mult : s*Real.pi = A*(∑ l ∈ range n, 1/b (2*l+1)))
    (d : ℕ → ℝ) (ran : ∀ k < N, -1/2 ≤ d k ∧ d k < 1/2)
    (grid : ∀ k < N, ∃ l : ℤ, d k = (s*u (F k)-(F k).val)/2-l) :
    ∃ v : ℕ → ℝ,
      (∀ k < N, |v k| ≤ 501/1000 ∧ ∃ l : ℤ, s*u (F k)-2*v k = (F k).val+2*(l:ℝ)) ∧
      ∀ i j : ℕ, i < j → j ≤ N →
        let L := ((j-i:ℕ):ℝ)
        |∑ k ∈ Ico i j, v k| ≤ 10^25*Real.sqrt L ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 1/10^21 → u (F (j-1)) ≤ t*((n:ℝ)/100) →
          A*(10^19*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
          (((Ico i j).filter (fun k => v k ≠ d k)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
          ∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
            |(((Ico i j).filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
              (y-x)*L| ≤ 8000*Real.sqrt L := by
  have pA : 0 < A := by linarith [Real.sqrt_nonneg 2]
  have gA : A ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have good (i j : ℕ) (hij : i < j) (hj : j ≤ N)
      (t : ℝ) (pt : 0 ≤ t) (ht : t ≤ 1/10^21) (low : u (F (j-1)) ≤ t*((n:ℝ)/100))
      (small : A*(10^19*(1/(n:ℝ)+t)+8*t^2*((j-i:ℕ):ℝ)) ≤ 1/Real.sqrt ((j-i:ℕ):ℝ)) :
      CradleNarrow.localGood d i j := by
    apply CradleTightLocal.align8 pA tune mult index grid hij hj
    intro k hk
    rw [mem_Ico] at hk
    have ik := index k (by omega)
    have ii := index i (by omega)
    have il := index (j-1) (by omega)
    have h₁ : F i ≤ F k := by omega
    have h₂ : F k ≤ F (j-1) := by omega
    have e := spring_chain_tight_phase_increment (by omega) pb sb c g f mono u0 V (F i) (F k) h₁
      t pt ht ((mono.monotone h₂).trans low)
    refine le_trans (mul_le_mul_of_nonneg_left e pA.le) (le_trans ?_ small)
    have diff : ((F k).val:ℝ) ≤ (F i).val + 2*((j-i:ℕ):ℝ) := by
      exact_mod_cast (show (F k).val ≤ (F i).val + 2*(j-i) by omega)
    apply mul_le_mul_of_nonneg_left _ pA.le
    linarith [mul_le_mul_of_nonneg_left diff (sq_nonneg t)]
  have short (i j : ℕ) (hij : i < j) (hj : j ≤ N) (sz : j-i ≤ 10^24) :
      CradleNarrow.localGood d i j := by
    refine good i j hij hj (1/10^40) (by norm_num) (by norm_num) ?_ ?_
    · linarith only [deep (j-1) (by omega)]
    have np : (10:ℝ)^50 ≤ n := by exact_mod_cast pn
    have len : ((j-i:ℕ):ℝ) ≤ 10^24 := by exact_mod_cast sz
    have n1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10^50) np
    have l1 : Real.sqrt ((j-i:ℕ):ℝ) ≤ 10^12 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [len]⟩
    have lj : 0 < j-i := by omega
    apply le_trans _ (one_div_le_one_div_of_le (by positivity) l1)
    apply le_trans (mul_le_mul_of_nonneg_right gA (by positivity))
    linarith only [n1,len]
  obtain ⟨v,hv,hc⟩ := cradle_three_gap_sparse_repairs N d ran short
  refine ⟨v,?_,?_⟩
  · intro k hk
    obtain ⟨l,hl⟩ := grid k hk
    obtain ⟨a,b⟩ := hv k hk
    refine ⟨a,?_⟩
    rcases b with h|h|h
    · exact ⟨l,by linarith⟩
    · exact ⟨l-1,by push_cast;linarith⟩
    · exact ⟨l+1,by push_cast;linarith⟩
  intro i j hij hj L
  refine ⟨(hc i j hij hj).1,?_⟩
  intro t pt ht low small
  have a := good i j hij hj t pt ht low small
  exact ⟨(hc i j hij hj).2 a,
    CradleTightLocal.cells8 hij (fun k hk => ran k ((mem_Ico.mp hk).2.trans_le hj)) a⟩
