import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleReferenceRounding
import AFTD.Kb.Physics.SpringChainSpacedReference
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainContrast

/-!
# perfect_cradle_exponential_gap_budget

Topic: classical_mechanics   Node: 467415e26c53

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. The source solves the inverse problem for prescribed odd gaps. This sufficient gap budget controls both maximum component ratios with only logarithmic dependence on the length. It includes exponentially long chains at fixed target contrast, beyond the polynomial regimes from the aggregate estimates. The gap cap still grows with length. Experiments 61593 and 61648 motivated the spacing and parity arguments.

Let n,Q≥1 and L≥0 be integers. For any odd D with 10¹⁵ Q³(L+1)≤D and 4(n+1)(nD)²≤2^L there exists a positive symmetric free chain with n+1 masses, all frequency gaps odd integers at most D, and maximum mass and spring contrast at most 1+1/Q².
-/

namespace CradleSegment
noncomputable section
theorem grow {x y : ℝ} {k : ℕ} (p : 0 ≤ x) (v : 0 ≤ y) (q : y ≤ 1)
    (u : k*x ≤ y/10) : (1+x)^k ≤ 1+y/4 := by
  have r : x/(1+x) ≤ x := div_le_self p (by linarith)
  have b := one_add_mul_le_pow (by rw [le_neg,div_le_iff₀ (by positivity)];linarith : -2 ≤ -(x/(1+x))) k
  have e : 1+ -(x/(1+x)) = (1+x)⁻¹ := by field_simp;ring
  rw [e,inv_pow] at b
  have w : 1-y/10 ≤ ((1+x)^k)⁻¹ := by
    linarith only [b,u,mul_le_mul_of_nonneg_left r (Nat.cast_nonneg k)]
  have z : (1-y/10)*(1+x)^k ≤ 1 := by
    simpa [inv_mul_cancel₀ (by positivity : (1+x)^k ≠ 0)] using
      mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (1+x)^k)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-y/10)
  nlinarith

theorem factor {Q : ℝ} {L : ℕ} (pq : 1 ≤ Q)
    {s B : ℝ} (e : s=10^6*Q^2*((L:ℝ)+1)) (d : B=1000*Q) :
    (1+1280/s)^(12*(2*(L+1)+1))*(1+2/B^2) ≤ 1+1/Q^2 := by
  have p : 0 < Q := by linarith
  have pw : 0 < s := by rw [e];positivity
  have q : 1/Q^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith
  have r : 2/B^2 ≤ (1/Q^2)/4 := by rw [d];field_simp;norm_num
  have f : ((12*(2*(L+1)+1):ℕ):ℝ)*(1280/s) ≤ (1/Q^2)/10 := by
    rw [e];push_cast;field_simp;linarith [Nat.cast_nonneg (α:=ℝ) L]
  have u := grow (by positivity) (by positivity) q f
  exact (mul_le_mul u (add_le_add_right r 1) (by positivity) (by positivity)).trans
    (by nlinarith [show 0 ≤ 1/Q^2 by positivity])
end
end CradleSegment

theorem perfect_cradle_exponential_gap_budget {n D Q L : ℕ} (pn : 1 ≤ n) (pq : 1 ≤ Q)
    (odd : Odd D) (large : 10^15 * Q^3 * (L+1) ≤ D)
    (room : 4*(n+1)*(n*D)^2 ≤ 2^L) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+1/(Q:ℝ)^2 := by
  let B := 1000*(Q:ℝ)
  let s := 10^6*(Q:ℝ)^2*((L:ℝ)+1)
  let t := 1/(4*((n:ℝ)+1))
  have y : 1 ≤ (Q:ℝ) := by exact_mod_cast pq
  have pB : 2 ≤ B := by unfold B;linarith
  have h : 3200 ≤ s := by
    unfold s
    nlinarith [mul_nonneg (sq_nonneg (Q:ℝ)) (Nat.cast_nonneg (α:=ℝ) L)]
  have ps : 0 < s := by linarith
  have pt : 0 < t := by unfold t;positivity
  have ut : t ≤ 1 := by
    unfold t;rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have bl : 4*((n:ℝ)+1)*((n:ℝ)*D)^2 ≤ 2^L := by exact_mod_cast room
  have b : ((n:ℝ)*D)^2 ≤ t*2^L := by unfold t;field_simp;linarith only [bl]
  have big : 10^15*(Q:ℝ)^3*((L:ℝ)+1) ≤ D := by exact_mod_cast large
  have both : 200000*B*s ≤ (D:ℝ)-4 := by
    unfold B s
    have y3 := one_le_pow₀ y (n:=3)
    linarith only [big,y3,mul_nonneg (by positivity : 0 ≤ (Q:ℝ)^3) (Nat.cast_nonneg (α:=ℝ) L)]
  have z : (1+1280/s)^(12*(2*(L+1)+1))*(1+2/B^2) ≤ 1+1/(Q:ℝ)^2 :=
    CradleSegment.factor y rfl rfl
  have pb : 0 ≤ 1+2/B^2 := by positivity
  have a : (1+1280/s)^(6*(2*(L+1)+1))*(1+2/B^2) ≤ 2 := by
    have y1 : 1/(Q:ℝ)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)];nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1 ≤ 1+1280/s from le_add_of_nonneg_right (by positivity))
        (show 6*(2*(L+1)+1) ≤ 12*(2*(L+1)+1) by omega)) pb) (by linarith)
  obtain ⟨u,m,k,⟨V⟩,h0,mm,km,g,old⟩ := spring_chain_spaced_reference pn pB ps
  have gap (i : Fin n) : s+4 ≤ u i.succ-u i.castSucc ∧ u i.succ-u i.castSucc ≤ (D:ℝ)-4 :=
    ⟨by linarith [(g i).1],(g i).2.trans both⟩
  have small : t*(((n:ℝ)+1)*((1+1280/s)^(6*(2*(L+1)+1))*(1+2/B^2))) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by positivity)) pt.le).trans
    unfold t;field_simp;norm_num
  obtain ⟨M,K,o,w⟩ := perfect_cradle_reference_rounding pn odd V h0 mm km h gap pt ut b pb old small
  exact ⟨M,K,o,w.trans z⟩
