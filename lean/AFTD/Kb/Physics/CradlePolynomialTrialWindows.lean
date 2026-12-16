import AFTD.Prelude
import AFTD.Kb.Physics.CradleRepairedSplitTrial
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_polynomial_trial_windows

Topic: classical_mechanics   Node: 8534acf1465d

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Split one family of real cardinal coefficients into two polynomial sums according to the chosen side. The direct correction excludes the central wave and preserves both negative evaluations. Use the full and masked bounds of cradle_repaired_split_trial.

With K=2M+1 and frequency shifts a,bⱼ−j of size at most e≤10⁻⁸, take an original polynomial P of degree ≤i≤n and a polynomial Qⱼ per harmonic |j|≤M. A direct harmonic has degree ≤i and vanishes at −u,−2u, while a reflected one has degree ≤n−i and includes the central index. There are real cardinal coefficients c with fourth-power decay and polynomials R,T of degrees ≤i,n−i. R subtracts the direct terms from P, preserving both negative evaluations, and R−(−1)ˡT subtracts each cⱼQⱼ with its corresponding sign. On every sample window of size L≥K² satisfying the discrepancy and sparse repair hypotheses, if P and the central signed polynomial approximate their shifted cosines to e/K and the other signed terms to 1/K, the squared residual sums to ≤10²²e²L/√K and the squared direct correction sums to ≤10¹⁸e²L.
-/

open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
open Polynomial

theorem cradle_polynomial_trial_windows {M n i : ℕ} {a e u : ℝ}
    (pM : 1 ≤ M) (hi : i ≤ n) (pe : 0 ≤ e) (se : e ≤ 1/10^8) (sa : |a| ≤ e)
    (b : ℤ → ℝ) (sb : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |b j-(j:ℝ)| ≤ e)
    (P : Polynomial ℝ) (dp : P.natDegree ≤ i) (Q : ℤ → Polynomial ℝ)
    (r : ℤ → ℕ) (r0 : r 0=1)
    (rows : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ),
      (r j=0 ∧ (Q j).natDegree ≤ i ∧ (Q j).eval (-u)=0 ∧ (Q j).eval (-(2*u))=0) ∨
      (r j=1 ∧ (Q j).natDegree ≤ n-i)) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    ∃ (c : ℤ → ℝ) (R T : Polynomial ℝ),
      (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m - if m=0 then 1 else 0)^4 ≤ (10000*e)^4) ∧
      R.natDegree ≤ i ∧ T.natDegree+i ≤ n ∧ R.eval (-u)=P.eval (-u) ∧
      R.eval (-(2*u))=P.eval (-(2*u)) ∧
      (∀ x : ℝ, R.eval x=P.eval x-∑ j ∈ J, (if r j=0 then c j else 0)*(Q j).eval x) ∧
      (∀ (x : ℝ) (l : ℕ), R.eval x-(-1:ℝ)^l*T.eval x =
        P.eval x-∑ j ∈ J, c j*((-1:ℝ)^(r j*l)*(Q j).eval x)) ∧
      ∀ (S : Finset ℕ) (d v θ Y : ℕ → ℝ) (l : ℕ → ℕ),
        let L := (S.card:ℝ)
        K^2 ≤ L → (∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) →
        (∀ k ∈ S, |v k| ≤ 3/2) →
        ((S.filter (fun k => v k ≠ d k)).card:ℝ) ≤ 4004*Real.sqrt L →
        (∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
          |((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
            (y-x)*L| ≤ 1000*Real.sqrt L) →
        (∀ k ∈ S, |P.eval (Y k)-Real.cos (θ k+2*Real.pi*a*v k)| ≤ e/K) →
        (∀ k ∈ S, ∀ j ∈ J, |(-1:ℝ)^(r j*l k)*(Q j).eval (Y k)-
          Real.cos (θ k+2*Real.pi*b j*v k)| ≤ (if j=0 then e else 1)/K) →
        (∑ k ∈ S, (R.eval (Y k)-(-1:ℝ)^(l k)*T.eval (Y k))^2) ≤ 10^22*e^2*L/Real.sqrt K ∧
        (∑ k ∈ S, (P.eval (Y k)-R.eval (Y k))^2) ≤ 10^18*e^2*L := by
  intro K J
  obtain ⟨c,hc,fit⟩ := cradle_repaired_split_trial pM pe se sa b sb
  let A := ∑ j ∈ J, Polynomial.C (if r j=0 then c j else 0)*Q j
  let R := P-A
  let T := ∑ j ∈ J, Polynomial.C (if r j=0 then 0 else c j)*Q j
  have dA : A.natDegree ≤ i := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rcases rows j hj with h|h
    · exact (natDegree_C_mul_le _ _).trans h.2.1
    simp [h.1]
  have dT : T.natDegree ≤ n-i := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rcases rows j hj with h|h
    · simp [h.1]
    exact (natDegree_C_mul_le _ _).trans h.2
  have val (x : ℝ) : R.eval x = P.eval x-∑ j ∈ J, (if r j=0 then c j else 0)*(Q j).eval x := by
    simp only [R,A,eval_sub,eval_finsetSum,eval_mul,eval_C]
  have zeroes (x : ℝ) (hx : x= -u ∨ x= -(2*u)) : R.eval x=P.eval x := by
    rw [val,sub_eq_self]
    refine sum_eq_zero fun j hj => ?_
    rcases rows j hj with ⟨s,_,ea,eb⟩|⟨s,_⟩
    · rcases hx with rfl|rfl
      · rw [ea,mul_zero]
      rw [eb,mul_zero]
    simp [s]
  have gap (x : ℝ) (l : ℕ) : R.eval x-(-1:ℝ)^l*T.eval x =
      P.eval x-∑ j ∈ J, c j*((-1:ℝ)^(r j*l)*(Q j).eval x) := by
    rw [val,sub_sub]
    simp only [T,eval_finsetSum,eval_mul,eval_C,mul_sum,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rcases rows j hj with h|h
    · simp [h.1]
    simp [h.1]
    ring
  refine ⟨c,R,T,hc,(natDegree_sub_le _ _).trans (max_le dp dA),by omega,zeroes _ (Or.inl rfl),
    zeroes _ (Or.inr rfl),val,gap,?_⟩
  intro S d v θ Y l L hl hd hv he hcnt hp hz
  let Z := fun (k : ℕ) (j : ℤ) => (-1:ℝ)^(r j*l k)*(Q j).eval (Y k)
  obtain ⟨res,sub⟩ := fit S d v θ (fun k => P.eval (Y k)) Z hl hd hv he hcnt hp hz
  constructor
  · simp_rw [gap]
    exact res
  let w := fun j => if r j=0 then (1:ℝ) else 0
  have sw (j : ℤ) (_ : j ∈ J) : |w j| ≤ 1 := by unfold w;split <;> norm_num
  have eq (k : ℕ) : P.eval (Y k)-R.eval (Y k)=∑ j ∈ J, (w j*c j)*Z k j := by
    rw [val,sub_sub_cancel]
    apply sum_congr rfl
    intro j _
    by_cases h : r j = 0 <;> simp [w,h,Z]
  simp_rw [eq]
  exact sub w (by simp [w,r0]) sw
