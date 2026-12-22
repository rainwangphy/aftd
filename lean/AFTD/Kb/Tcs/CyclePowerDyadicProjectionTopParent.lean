import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent

/-!
# cycle_power_dyadic_projection_top_parent

Topic: combinatorics   Node: 33b26a7aba6b

Provenance: helper lemma. RT-1, OP-205 (arXiv:2610.15635). Helper for the cycle-power equivalence covering problem, in the integer class model with no count or periodicity hypothesis.

Consider tight integer Boolean class models with exact dyadic ownership and full ordinary pair coverage. At width 16g for g = 2^j, a selected offset maps modulo 8g to a selected offset of the outer projection onto the first and last 4g positions.
-/

theorem cycle_power_dyadic_projection_top_parent (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (g : ℕ) (he : g = 2^j) (r : ℤ) (a : ℕ) (ha : a < 8*g)
    (h : x r a = true ∨ x r (a+8*g) = true) :
    cycle_power_dyadic_outer_projection (j+4) (j+2) (x r) a = true := by
  have hg : 0 < g := by rw [he]; positivity
  have e2 : (2:ℕ)^(j+1)=2*g := by rw [he]; ring
  have e4 : (2:ℕ)^(j+2)=4*g := by rw [he]; ring
  have e8 : (2:ℕ)^(j+3)=8*g := by rw [he]; ring
  have ec : (2:ℤ)^j = (g:ℤ) := by rw [he]; push_cast; rfl
  have eD : (2:ℕ)^(j+4)=16*g := by rw [he]; ring
  have pa := cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega)
    (by omega) _ (htight r) a (by omega)
  rw [show a+2^(j+4)-2^(j+3)=a+8*g by omega] at pa
  unfold cycle_power_dyadic_outer_projection
  split
  · next h' => exact h.elim id (pa.1 h')
  · next h' =>
      rw [show a+2^(j+4)-2^(j+2+1)=a+8*g by omega]
      exact h.elim (pa.2 (by change 2^(j+2) ≤ a; omega)) id
