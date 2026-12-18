import AFTD.Prelude
import AFTD.Kb.Tcs.LuTridiagonalCubicLift
import AFTD.Kb.Tcs.LuWeightedWord

/-!
# lu_tridiagonal_cubic_tower

Topic: graphs   Node: 4c628914b2d3

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Cubic substitution of cyclic tridiagonal transfers, experiments 65955, 65957, 65959 and 65962.

Over any field where a(1−a)−1 has no root there are lists of pairs of lengths 3^j with all second entries nonzero, transfer trace X to that length and determinant one. Start with the single pair (0,1) and apply lu_tridiagonal_cubic_lift by induction.
-/

open Polynomial LUPot in
theorem lu_tridiagonal_cubic_tower (F : Type) [Field F] (hq : ∀ a : F, LUPot.q a ≠ 0)
    (j : ℕ) : ∃ u : List (F × F), good u ∧ u.length = 3^j ∧
      (P X u).trace = X^u.length ∧ (P X u).det = 1 := by
  induction j with
  | zero =>
    use [(0, 1)]
    have hP : P X ([(0, 1)] : List (F × F)) = LUJac.M X 1 := by
      change P X [] * LUJac.M (X - C 0) 1 = _
      rw [P.eq_1]
      simp
    refine ⟨?_, rfl, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact one_ne_zero
    · rw [hP]
      simp [LUJac.M, Matrix.trace_fin_two]
    · rw [hP]
      simp [LUJac.M, Matrix.det_fin_two]
  | succ j ih =>
    obtain ⟨u, hu, hlen, htr, hdet⟩ := ih
    obtain ⟨v, hv, hlenv, htrv, hdetv⟩ := lu_tridiagonal_cubic_lift hq u hu htr hdet
    refine ⟨v, hv, ?_, htrv, hdetv⟩
    rw [hlenv, hlen, pow_succ, mul_comm]
