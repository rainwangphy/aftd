import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.SahooTournamentMatrix
import AFTD.Kb.Tcs.HermitianTournamentRigidity

/-!
# ordered_tournament_top_value

Topic: graphs   Node: 0446018056ba

Provenance: helper lemma. OP-4843, arXiv:2612.48747, Proposition 3.2. Top value for the transitive tournament, with an arbitrary order of the vertices. Used in the proof of Conjecture 9.3.

For a tournament of positive order n whose arcs agree with a given ordering of its vertices, cot(π/(4n))−1 is in the real spectrum of its Hermitian adjacency matrix and bounds that spectrum from above.
-/

namespace HT

private lemma phase_cot (x : ℝ) : Real.cot x = (Real.tan x)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

private lemma phase_pow (n : ℕ) {x : ℝ} (hs : 0 < Real.sin x) :
    (((Real.cot x : ℂ) - Complex.I) / ((Real.cot x : ℂ) + Complex.I)) ^ n =
      Complex.exp (((-(2 * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
  have nz : (Real.sin x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have e : (Real.cot x : ℂ) * (Real.sin x : ℂ) = (Real.cos x : ℂ) := by
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, div_mul_cancel₀ _ nz]
  have ratio : ((Real.cot x : ℂ) - Complex.I) / ((Real.cot x : ℂ) + Complex.I) =
      Complex.exp (((-x : ℝ) : ℂ) * Complex.I - (x : ℂ) * Complex.I) := by
    rw [← mul_div_mul_right _ _ nz, Complex.exp_sub,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, sub_mul, add_mul, e]
    congr 1 <;> ring
  rw [ratio, ← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  ring

theorem phase {n : ℕ} (hn : 0 < n) (t : ℝ)
    (ht : Real.cot (Real.pi / (4 * (n : ℝ))) - 1 ≤ t) :
    ((((t : ℂ) + 1 - Complex.I) / ((t : ℂ) + 1 + Complex.I)) ^ n = -Complex.I) ↔
      t = Real.cot (Real.pi / (4 * (n : ℝ))) - 1 := by
  let x := Real.pi / (4 * (n : ℝ))
  change Real.cot x - 1 ≤ t at ht
  change _ ↔ t = Real.cot x - 1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hx : 0 < x := by
    dsimp only [x]
    exact div_pos Real.pi_pos (by positivity)
  have angle : 2 * (n : ℝ) * x = Real.pi / 2 := by
    dsimp only [x]
    field_simp
    ring
  have top : x < Real.pi / 2 := by
    linarith [mul_le_mul_of_nonneg_right one hx.le]
  have bot : -(Real.pi / 2) < x := by linarith [Real.pi_pos]
  have cp : 0 < Real.cot x := by
    rw [phase_cot]
    exact inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two hx top)
  have bound : Real.cot x ≤ t + 1 := by linarith
  have ip : 0 < (t + 1)⁻¹ := inv_pos.mpr (cp.trans_le bound)
  let y := Real.arctan ((t + 1)⁻¹)
  have hy : 0 < y := Real.arctan_pos.mpr ip
  have sy : 0 < Real.sin y := Real.sin_arctan_pos.mpr ip
  have cy : Real.cot y = t + 1 := by
    dsimp only [y]
    rw [phase_cot, Real.tan_arctan, inv_inv]
  have ax : Real.arctan ((Real.cot x)⁻¹) = x := by
    rw [phase_cot, inv_inv, Real.arctan_tan bot top]
  have yx : y ≤ x := (Real.arctan_mono (inv_anti₀ cp bound)).trans_eq ax
  have cast : (t : ℂ) + 1 = (Real.cot y : ℂ) := by
    rw [cy, Complex.ofReal_add, Complex.ofReal_one]
  rw [cast, phase_pow n sy]
  constructor
  · intro h
    have hz := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.I_re, neg_zero] at hz
    have ey : y = x := by
      by_contra ne
      have lt : 2 * (n : ℝ) * y < Real.pi / 2 := by
        rw [← angle]
        exact mul_lt_mul_of_pos_left (lt_of_le_of_ne yx ne) (by positivity)
      have pos : 0 < 2 * (n : ℝ) * y := by positivity
      have hc : 0 < Real.cos (-(2 * (n : ℝ) * y)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
      exact hc.ne' hz
    rw [ey] at cy
    linarith
  · intro e
    have ey : y = x := by
      dsimp only [y]
      rw [show t + 1 = Real.cot x by linarith, ax]
    rw [ey, angle, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

end HT
namespace HT

open Finset

private noncomputable def sweep {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ j : Fin n, (if j.val < k then 1 - Complex.I else 1 + Complex.I) * x (σ j)

private theorem sweepEnd {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    sweep σ x n = -Complex.I * sweep σ x 0 := by
  unfold sweep
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [if_pos j.isLt, if_neg (Nat.not_lt_zero _), ← mul_assoc]
  rw [neg_mul, mul_add, mul_one, Complex.I_mul_I]
  ring

private theorem sweepStep {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ)
    (k : ℕ) (hk : k < n) :
    sweep σ x (k+1) = sweep σ x k - 2 * Complex.I * x (σ ⟨k,hk⟩) := by
  have sub : sweep σ x (k+1) - sweep σ x k = -(2 * Complex.I * x (σ ⟨k,hk⟩)) := by
    unfold sweep
    rw [← sum_sub_distrib, sum_eq_single (⟨k,hk⟩ : Fin n)]
    · simp only [Nat.lt_succ_self, lt_self_iff_false, if_true, if_false]
      ring
    · intro j _ hj
      have ne : j.val ≠ k := fun e => hj (Fin.ext e)
      by_cases h : j.val < k
      · rw [if_pos (by omega : j.val < k+1), if_pos h, sub_self]
      · rw [if_neg (by omega : ¬j.val < k+1), if_neg h, sub_self]
    · simp
  linear_combination sub

private theorem sweepRow {n : ℕ} (T : Digraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, T.Adj (σ i) (σ j) ↔ i < j) (x : Fin n → ℂ) (i : Fin n) :
    sweep σ x i.val - (sahoo_tournament_matrix T).mulVec x (σ i) =
      (1 + Complex.I) * x (σ i) := by
  classical
  unfold sweep Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp σ (fun j => (sahoo_tournament_matrix T) (σ i) j * x j),
    ← sum_sub_distrib, sum_eq_single i]
  · simp [sahoo_tournament_matrix]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · have hv : j.val < i.val := h
      simp [sahoo_tournament_matrix, hv, σ.injective.ne hj.symm, hσ, not_lt_of_ge h.le]
    · have hv : ¬j.val < i.val := not_lt_of_ge h.le
      simp [sahoo_tournament_matrix, hv, σ.injective.ne hj.symm, hσ, h]
  · simp

theorem recurrence {n : ℕ} (hn : 0 < n) (T : Digraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, T.Adj (σ i) (σ j) ↔ i < j) (t : ℝ) :
    (∃ x : Fin n → ℂ, x ≠ 0 ∧ (sahoo_tournament_matrix T).mulVec x = (t : ℂ) • x) ↔
      (((t : ℂ) + 1 - Complex.I) / ((t : ℂ) + 1 + Complex.I)) ^ n = -Complex.I := by
  let D := (t : ℂ) + 1 + Complex.I
  let r := ((t : ℂ) + 1 - Complex.I) / D
  have hD : D ≠ 0 := by
    intro e
    have a := congrArg Complex.im e
    norm_num [D] at a
  have hr : r * D = D - 2 * Complex.I := by
    unfold r
    rw [div_mul_cancel₀ _ hD]
    unfold D
    ring
  have rows (x : Fin n → ℂ) :
      (sahoo_tournament_matrix T).mulVec x = (t : ℂ) • x ↔
      ∀ i : Fin n, sweep σ x i.val = D * x (σ i) := by
    constructor
    · intro e i
      have a := sweepRow T σ hσ x i
      rw [e, Pi.smul_apply, smul_eq_mul] at a
      unfold D
      linear_combination a
    · intro e
      funext j
      obtain ⟨i,rfl⟩ := σ.surjective j
      rw [Pi.smul_apply, smul_eq_mul]
      have a := e i
      unfold D at a
      linear_combination a - sweepRow T σ hσ x i
  change _ ↔ r ^ n = -Complex.I
  constructor
  · rintro ⟨x,hx,e⟩
    have a := (rows x).mp e
    have geom (k : ℕ) (hk : k ≤ n) : sweep σ x k = r^k * sweep σ x 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have u : k < n := hk
        have b : sweep σ x k = D * x (σ ⟨k,u⟩) := a ⟨k,u⟩
        calc
          sweep σ x (k+1) = r * sweep σ x k := by
            rw [sweepStep σ x k u, b, ← mul_assoc r, hr]
            ring
          _ = r^(k+1) * sweep σ x 0 := by rw [ih u.le, pow_succ]; ring
    have nz : sweep σ x 0 ≠ 0 := by
      intro z
      apply hx
      funext j
      obtain ⟨i,rfl⟩ := σ.surjective j
      have b := a i
      rw [geom i.val i.isLt.le, z, mul_zero] at b
      exact (mul_eq_zero.mp b.symm).resolve_left hD
    apply mul_right_cancel₀ nz
    exact (geom n le_rfl).symm.trans (sweepEnd σ x)
  · intro root
    let x : Fin n → ℂ := fun j => r ^ (σ.symm j).val
    have val (i : Fin n) : x (σ i) = r ^ i.val := by simp [x]
    have nz : x ≠ 0 := by
      intro z
      have a := val ⟨0,hn⟩
      rw [z] at a
      simp at a
    refine ⟨x,nz,(rows x).mpr ?_⟩
    have geom (k : ℕ) (hk : k ≤ n) :
        sweep σ x k = sweep σ x 0 + D * (r^k - 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have u : k < n := hk
        have b : x (σ ⟨k,u⟩) = r^k := val ⟨k,u⟩
        rw [sweepStep σ x k u, ih u.le, b, pow_succ]
        linear_combination -(r^k) * hr
    have first : sweep σ x 0 = D := by
      have b := geom n le_rfl
      rw [sweepEnd, root] at b
      have c : -Complex.I - 1 ≠ 0 := by
        intro e
        have a := congrArg Complex.re e
        norm_num at a
      apply mul_left_cancel₀ c
      linear_combination b
    intro i
    rw [geom i.val i.isLt.le, first, val]
    ring

end HT

theorem ordered_tournament_top_value
    {n : ℕ} (hn : 0 < n) (T : Digraph (Fin n)) (hT : digraph_is_tournament T)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i j, T.Adj (σ i) (σ j) ↔ i < j) :
    let c := Real.cot (Real.pi / (4 * (n : ℝ))) - 1
    c ∈ spectrum ℝ (sahoo_tournament_matrix T) ∧
    ∀ t ∈ spectrum ℝ (sahoo_tournament_matrix T), t ≤ c := by
  let c := Real.cot (Real.pi / (4 * (n : ℝ))) - 1
  have test (t : ℝ) (ht : c ≤ t) :
      t ∈ spectrum ℝ (sahoo_tournament_matrix T) ↔ t = c := by
    rw [HT.spectral _ (HT.herm hT), HT.recurrence hn T σ hσ, HT.phase hn t ht]
  exact ⟨(test c le_rfl).mpr rfl, fun t h =>
    le_of_not_gt fun lt => lt.ne' ((test t lt.le).mp h)⟩
