import AFTD.Prelude
import AFTD.Kb.Physics.CradleSlowPhaseEnergy
import AFTD.Kb.Physics.CradleArcsineIntervalBounds

/-!
# cradle_arcsine_prefix_energy

Topic: classical_mechanics   Node: f4bd16f36ba6

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Subtract the total quantization error times the initial slope ratio from the phase. The corrected increments have errors proportional to that ratio even at sites close to zero. Apply the slow phase estimate and then restore the original phase.

For 1/4≤aⱼ≤1 write Pᵢ(x)=∑_{j<i}2 arcsin(aⱼx). Let 2i≤n with positive total initial slope, and x₀,…,x_N in [0,1/100] start at zero and satisfy |Pₙ(xⱼ)−πj|≤1/1000. Then ∑_{j<N} cos² Pᵢ(xⱼ) ≥ N/30000.
-/

open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

theorem cradle_arcsine_prefix_energy {n N : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/4 ≤ a j ∧ a j ≤ 1) (i : ℕ) (hi : 2*i ≤ n)
    (x : ℕ → ℝ) (zx : x 0=0) (hx : ∀ j ≤ N, 0 ≤ x j ∧ x j ≤ 1/100) :
    let P := fun (h : ℕ) (w : ℝ) => ∑ k ∈ Finset.range h, 2*Real.arcsin (a k*w)
    0 < (∑ k ∈ Finset.range n, 2*a k) →
    (∀ j ≤ N, |P n (x j)-Real.pi*j| ≤ 1/1000) →
    (N:ℝ)/30000 ≤ ∑ j ∈ Finset.range N, Real.cos (P i (x j))^2 := by
  intro P ps q
  let D := fun h => ∑ k ∈ range h, 2*a k
  let S := D n
  change 0 < S at ps
  have all := cradle_arcsine_interval_bounds a ha
  obtain ⟨pi,_,di,bi⟩ := all i (by omega)
  have bn := (all n le_rfl).2.2.2
  let τ := D i/S
  have pt : 0 ≤ τ := div_nonneg pi ps.le
  have st : τ ≤ 4/5 := (div_le_iff₀ ps).mpr (by linarith only [di hi])
  have eq : τ*S=D i := div_mul_cancel₀ _ ps.ne'
  let θ := fun j : ℕ => P i (x j)-τ*(P n (x j)-Real.pi*j)
  have first : θ 0=0 := by simp [θ,P,zx]
  have step (j : ℕ) (hj : j < N) : |θ (j+1)-θ j-Real.pi*τ| ≤ τ/100 := by
    obtain ⟨p,r⟩ := hx j hj.le
    obtain ⟨p',r'⟩ := hx (j+1) hj
    obtain ⟨dn,an⟩ := bn _ _ _ (by norm_num) p r p' r'
    have du := (bi _ _ _ (by norm_num) p r p' r').1
    let δ := x (j+1)-x j
    let F := fun k => P k (x (j+1))-P k (x j)
    have h : S*|δ| ≤ 5 := by
      apply an.trans
      have g := abs_le.mp (q j hj.le)
      have g' := abs_le.mp (q (j+1) hj)
      push_cast at g'
      rw [abs_le]
      constructor <;> linarith only [g,g',Real.pi_lt_four,Real.pi_pos]
    have e : θ (j+1)-θ j-Real.pi*τ = (F i-D i*δ)-τ*(F n-S*δ) := by
      unfold θ F
      push_cast
      linear_combination -δ*eq
    rw [e]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg pt]
    apply (add_le_add du (mul_le_mul_of_nonneg_left dn pt)).trans
    change D i * (2*(1/100)^2)*|δ| + τ*(S*(2*(1/100)^2)*|δ|) ≤ _
    rw [←eq]
    linarith only [mul_le_mul_of_nonneg_left h pt,pt]
  have lo := cradle_slow_phase_energy pt st θ first step
  have comp (j) (hj : j ∈ range N) :
      Real.cos (θ j)^2 ≤ 2*Real.cos (P i (x j))^2+2*(1/1000)^2 := by
    have dif : |Real.cos (θ j)-Real.cos (P i (x j))| ≤ 1/1000 := by
      apply (Real.abs_cos_sub_cos_le _ _).trans
      unfold θ
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg pt]
      exact (mul_le_mul_of_nonneg_left (q j (mem_range.mp hj).le) pt).trans (by linarith)
    have sq := pow_le_pow_left₀ (abs_nonneg _) dif 2
    rw [sq_abs] at sq
    linarith only [sq,sq_nonneg (Real.cos (θ j)-2*Real.cos (P i (x j)))]
  have est := lo.trans (sum_le_sum comp)
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at est
  linarith [Nat.cast_nonneg (α:=ℝ) N]
