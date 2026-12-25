import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# stern_diatomic_border_solutions

Topic: elementary_number_theory   Node: 1ef3e0b5edcd

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Projection for the even orders of the three-term filter after doubling the shift.

Write b for half the sum of three consecutive diatomic values. If the Hankel matrix K on b at shift h of order n is nonsingular, there are integer coefficient vectors p,w of length n+1, with final entries respectively nonzero and zero, such that p and w+xp annihilate all n rows at that shift. In row i the evaluations are sums of b(j+i+h) times the corresponding coefficients.
-/

lemma stern_diatomic_border_solutions_ev_smul (g : ℕ → ℤ) {n : ℕ} (c : ℤ) (p : Fin n → ℤ) (k : ℕ) :
    DiatomicSecond.ev g (c • p) k = c * DiatomicSecond.ev g p k := by
  dsimp [DiatomicSecond.ev]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma stern_diatomic_border_solutions_mulVec_adjugate_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    A.mulVec (A.adjugate.mulVec v) = A.det • v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma stern_diatomic_border_solutions_ev_snoc (g : ℕ → ℤ) {n : ℕ} (p : Fin n → ℤ) (x : ℤ) (k : ℕ) :
    DiatomicSecond.ev g (Fin.snoc p x) k =
      (∑ j : Fin n, g (j.val + k) * p j) + g (n + k) * x := by
  dsimp [DiatomicSecond.ev]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma stern_diatomic_border_solutions_mulVec_hankel (g : ℕ → ℤ) (h n : ℕ) (p : Fin n → ℤ) (i : Fin n) :
    (LUMoment.hankel g h n).mulVec p i = ∑ j : Fin n, g (j.val + i.val + h) * p j := by
  dsimp [Matrix.mulVec, LUMoment.hankel]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp
  rw [show (i : ℕ) + (j : ℕ) + h = (j : ℕ) + (i : ℕ) + h by omega]

lemma stern_diatomic_border_solutions_ev_snoc_hankel (g : ℕ → ℤ) (h n : ℕ) (p : Fin n → ℤ) (x : ℤ) (i : Fin n) :
    DiatomicSecond.ev g (Fin.snoc p x) (i.val + h) =
      (LUMoment.hankel g h n).mulVec p i + g (n + i.val + h) * x := by
  rw [stern_diatomic_border_solutions_ev_snoc, stern_diatomic_border_solutions_mulVec_hankel]
  simp only [add_assoc]

theorem stern_diatomic_border_solutions (h n : ℕ)
    (hr : (LUMoment.hankel DiatomicLift.t h n).det ≠ 0) :
    ∃ p w : Fin (n+1) → ℤ, p (Fin.last n) ≠ 0 ∧ w (Fin.last n) = 0 ∧
      (∀ i : Fin n, DiatomicSecond.ev DiatomicLift.t p (i.val+h) = 0) ∧
      (∀ i : Fin n, DiatomicSecond.ev DiatomicLift.t w (i.val+h) +
        DiatomicSecond.ev DiatomicLift.t p (i.val+h+1) = 0) := by
  let K := LUMoment.hankel DiatomicLift.t h n
  let D := K.det
  let v : Fin n → ℤ := fun i => DiatomicLift.t (n + i.val + h)
  let p0' : Fin n → ℤ := - K.adjugate.mulVec v
  let p0 : Fin (n + 1) → ℤ := Fin.snoc p0' D
  let p : Fin (n + 1) → ℤ := D • p0
  let u0 : Fin n → ℤ := fun i => DiatomicSecond.ev DiatomicLift.t p0 (i.val + h + 1)
  let w' : Fin n → ℤ := - K.adjugate.mulVec u0
  let w : Fin (n + 1) → ℤ := Fin.snoc w' 0
  refine ⟨p, w, ?_, ?_, ?_, ?_⟩
  · dsimp [p, p0]
    rw [Fin.snoc_last]
    exact mul_ne_zero hr hr
  · dsimp [w]
    rw [Fin.snoc_last]
  · intro i
    rw [stern_diatomic_border_solutions_ev_smul]
    have hp0 : DiatomicSecond.ev DiatomicLift.t p0 (i.val + h) = 0 := by
      rw [stern_diatomic_border_solutions_ev_snoc_hankel]
      have h1 : K.mulVec p0' = - (D • v) := by
        dsimp [p0']
        rw [Matrix.mulVec_neg, stern_diatomic_border_solutions_mulVec_adjugate_mul]
      rw [h1]
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hp0, mul_zero]
  · intro i
    have hw : DiatomicSecond.ev DiatomicLift.t w (i.val + h) = - (D * u0 i) := by
      rw [stern_diatomic_border_solutions_ev_snoc_hankel]
      have h2 : K.mulVec w' = - (D • u0) := by
        dsimp [w']
        rw [Matrix.mulVec_neg, stern_diatomic_border_solutions_mulVec_adjugate_mul]
      rw [h2]
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
    have hp : DiatomicSecond.ev DiatomicLift.t p (i.val + h + 1) = D * u0 i := by
      rw [stern_diatomic_border_solutions_ev_smul]
    rw [hw, hp, neg_add_cancel]
