import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossLocalMinimumUpper
import AFTD.Kb.Tcs.QubitCompressionLossBadLocalMinimum
import AFTD.Kb.Tcs.QubitTracelessFrameHilbertSchmidtBessel
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# qubit_compression_loss_worst_local_minimum_limit

Topic: quantum   Node: 3320418ef05e

Provenance: original. Related work: OP-3544, IN-2261. Theorem 1 and equations (3) and (7) of arXiv:2612.14414 give a zero-loss guarantee for at most n−2 Hermitian matrices and use local variations of the loss. The paper does not give the worst loss at a local minimum in the critical dimension. OP-3544 asks for the global guarantee. Here the local analogue is resolved asymptotically. Experiment 67078.

For every real ε>0 there is a natural N such that for every n≥N both conclusions hold. For any n−1 traceless trace-orthonormal Hermitian complex n by n matrices A, the loss at every local minimum Q among complex n by two frames with orthonormal columns is less than 1/2+ε. Also there exists such a family and two orthonormal frames Q,R for it, with loss zero at R and strictly above 1/2−ε at Q. For all matrices V sufficiently near this Q, if V has orthonormal columns its loss is at least that at Q and is strictly greater whenever VVᴴ ≠ QQᴴ. Local minima are relative to column orthonormality in the usual matrix topology.
-/

namespace QSpur
open Matrix Complex Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

lemma lim (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ (A : Family n) (Q : Plane n),
        (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace=0) →
        (∀ i j, (A i*A j).trace=if i=j then 1 else 0) → Qᴴ*Q=1 →
        (∀ᶠ V in 𝓝 Q, Vᴴ*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V) →
        qubit_compression_loss A Q < 1/2 + ε) ∧
      (∃ (A : Family n) (Q R : Plane n),
        (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
        (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧ Qᴴ*Q=1 ∧ Rᴴ*R=1 ∧
        qubit_compression_loss A R = 0 ∧ 1/2 - ε < qubit_compression_loss A Q ∧
        (∀ᶠ V in 𝓝 Q, Vᴴ*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V ∧
          (V*Vᴴ≠Q*Qᴴ → qubit_compression_loss A Q < qubit_compression_loss A V))) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (38 + 8 / ε^2 + 1/ε)
  refine ⟨N,?_⟩
  intro n hn
  have lt := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  have l : 0 < 8/ε^2 := by positivity
  have r : 0 < 1/ε := by positivity
  have h38 : (38:ℝ)< n := by linarith
  have h6 : 6 ≤ n := by exact_mod_cast (by linarith : (6:ℝ)≤n)
  constructor
  · intro A Q ha _ hg hq hm
    by_contra! p
    have z := upper n h6 A Q ha hg hq hm (by linarith)
    let f := qubit_compression_loss A Q
    have h : f < 1 := by
      by_contra! c
      have q : 0 ≤ (f-1)*(f-1/4) := by nlinarith
      have s : 0 ≤ ((n:ℝ)-37)*(f-1/2)^2 := by
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have strict : 0 < ((n:ℝ)-37)*(f-1/2)^2 := by
        exact mul_pos (by linarith) (pow_pos (by linarith) 2)
      change ((n:ℝ)-5)*(f-1/2)^2 ≤ 8*f at z
      linarith only [z,q,strict]
    have q : 8/ε^2 < (n:ℝ)-5 := by linarith
    have b := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp q
    have c : ((n:ℝ)-5)*ε^2 ≤ ((n:ℝ)-5)*(f-1/2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le (by dsimp [f]; linarith) 2) (by linarith)
    change ((n:ℝ)-5)*(f-1/2)^2 ≤ 8*f at z
    linarith only [h,b,c,z]
  · obtain ⟨A,Q,R,ha,h0,hg,hq,hr,hc,hf,_,hl⟩ := trap n h6
    refine ⟨A,Q,R,ha,h0,hg,hq,hr,hc,?_,hl⟩
    have v : 1/ε < (n:ℝ)-1 := by linarith
    rw [hf,lt_div_iff₀ (by linarith)]
    linarith only [(div_lt_iff₀ he).mp v]
end
end QSpur

theorem qubit_compression_loss_worst_local_minimum_limit (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin 2) ℂ),
        (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace=0) →
        (∀ i j, (A i*A j).trace=if i=j then 1 else 0) → Q.conjTranspose*Q=1 →
        (∀ᶠ V in nhds Q, V.conjTranspose*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V) →
        qubit_compression_loss A Q < 1/2 + ε) ∧
      (∃ (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ) (Q R : Matrix (Fin n) (Fin 2) ℂ),
        (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
        (∀ i j, (A i * A j).trace = if i=j then 1 else 0) ∧ Q.conjTranspose*Q=1 ∧ R.conjTranspose*R=1 ∧
        qubit_compression_loss A R = 0 ∧ 1/2 - ε < qubit_compression_loss A Q ∧
        (∀ᶠ V in nhds Q, V.conjTranspose*V=1 → qubit_compression_loss A Q ≤ qubit_compression_loss A V ∧
          (V*V.conjTranspose≠Q*Q.conjTranspose → qubit_compression_loss A Q < qubit_compression_loss A V))) := by exact QSpur.lim ε he
