import AFTD.Prelude
import AFTD.Kb.Tcs.SignedTerminalForkGraftNestedTransfer

/-!
# iterated_opposite_terminal_fork_vanishing_order

Topic: graphs   Node: 28f551777bf8

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

For the signed unequal-fork substitution recurrence, the response after k grafts is divisible by the kth power of a perturbation variable whenever both length parameters start at one.
-/

open Polynomial TerminalFork in
theorem iterated_opposite_terminal_fork_vanishing_order
    {R : Type*} [CommRing R] (F : R[X] → R[X] → R[X]) (g d : R[X])
    (hg : g.coeff 0=1) (hd : d.coeff 0=1) (s l k : ℕ) (a b : R[X]) :
    X^k ∣ iterate s l F g d k a b := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have zero_ : X ∣ multiplier s l b g d := by
      apply X_dvd_iff.mpr
      simp [multiplier,coeff_zero_eq_eval_zero] at hg hd ⊢
      simp [hg,hd]
    rw [iterate,pow_succ']
    exact mul_dvd_mul zero_ (ih _ _)
