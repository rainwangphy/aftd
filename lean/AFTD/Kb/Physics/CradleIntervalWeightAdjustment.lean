import AFTD.Prelude
import AFTD.Kb.Physics.CradleIntervalProductLinearization
import AFTD.Kb.Physics.CradleParityWeightSelection
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_interval_weight_adjustment

Topic: classical_mechanics   Node: b31107851035

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Reindex the product by the injection listing the movers. Apply the existing interval product linearization at fixed labels and use the empty product for zero movers.

Take a nonnegative frequency list u, a second list v and a set P. At movers enumerated injectively by E on 0 through m−1 suppose u increases by at least G per index, has distances ≥G from P, the changes have size at most 4 and their interval sums are bounded by C times square root of length. For C≥1 and G≥3200C, the absolute parity weight adjustment on P, twice the deviation of the paired product from one, is bounded by 96C/G everywhere.
-/

open Finset
set_option maxHeartbeats 1600000

theorem cradle_interval_weight_adjustment {n m : ℕ} {u v : Fin (n+1) → ℝ} {C G : ℝ}
    {P : Finset (Fin (n+1))} (E : Fin m → Fin (n+1)) (inj : Function.Injective E)
    (pc : 1 ≤ C) (pg : 3200*C ≤ G) (pu : ∀ i, 0 ≤ u i)
    (sep : ∀ i j : Fin m, i ≤ j → G*((j.val:ℝ)-i.val) ≤ u (E j)-u (E i))
    (far : ∀ i ∈ P, ∀ j, G ≤ |u i-u (E j)|)
    (short : ∀ j, |v (E j)-u (E j)| ≤ 4)
    (cost : ∀ i j : Fin m, i ≤ j →
      |∑ l ∈ Finset.Icc i j, (v (E l)-u (E l))| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    ∀ j, |CradleSelect.adjust P (Finset.univ.image E) u v j| ≤ 96*C/G := by
  have pp : 0 < G := by linarith
  intro j
  rw [CradleSelect.adjust]
  split
  · rename_i hj
    cases m with
    | zero => simp; positivity
    | succ m =>
      rw [prod_image inj.injOn,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have h := (cradle_interval_product_linearization (y:=fun i => u (E i))
        (v:=fun i => v (E i)) pc pg (pu j) (fun _ => pu _) sep (far j hj) short cost).1
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by rw [div_div_eq_mul_div];ring)
  rw [abs_zero]
  positivity
