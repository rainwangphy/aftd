import AFTD.Prelude
import AFTD.Kb.Physics.CradleCyclicProductControl
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_cyclic_cardinal_decay

Topic: classical_mechanics   Node: a38b7936c7db

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Compare products at the center and the interpolation node via the common regular grid. Restore the omitted factors and use the scaled sine separation together with the integer distance estimate to recover inverse distance decay.

For M≥4 on the cyclic grid I from −M through M put K=2M+1, S(x)=sin(πx/K) and W wrapping to I. Assume |a|≤1, |bⱼ−j|≤1, K|S(a−bⱼ)|≥1/4 for j≠0 and K|S(bₘ−bⱼ)|≥1/4 for j≠m. Suppose d(j)=bⱼ−j satisfies the cyclic interval discrepancy bound with C≥0 at every m, so the sum of d(W(m+l))−d(W(m−l)) over any interval of h distances in 1 through M has magnitude ≤C√h. For each m∈I, the absolute product of S(a−bⱼ)/S(bₘ−bⱼ) over j≠m in I, times 1+|m|, is at most 256 exp(200200+16C).
-/

open Finset CradleCard Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

theorem cradle_cyclic_cardinal_decay {M : ℕ} {C a : ℝ} (pm : 4 ≤ M) (pc : 0 ≤ C)
    (sa : |a| ≤ 1) (b : ℤ → ℝ) (sb : ∀ j ∈ CradleCard.I M, |b j-(j:ℝ)| ≤ 1)
    (far : ∀ j ∈ (CradleCard.I M).erase 0,
      1/4 ≤ CradleCard.K M*|CradleCard.S M (a-b j)|)
    (sep : ∀ m ∈ CradleCard.I M, ∀ j ∈ (CradleCard.I M).erase m,
      1/4 ≤ CradleCard.K M*|CradleCard.S M (b m-b j)|)
    (cost : let d := fun j : ℤ => b j-(j:ℝ)
      ∀ m ∈ CradleCard.I M, ∀ i j : Fin M, i ≤ j →
      |∑ l ∈ Finset.Icc i j, (d (CradleCard.W M (m+((l.val:ℤ)+1)))-
        d (CradleCard.W M (m-((l.val:ℤ)+1))))| ≤ C*Real.sqrt ((j.val:ℝ)+1-i.val))
    (m : ℤ) (hm : m ∈ CradleCard.I M) :
    (1+|(m:ℝ)|) * |CradleCard.card M a b m| ≤ 256*Real.exp (200200+16*C) := by
  obtain ⟨p0,h0⟩ := cradle_cyclic_product_control pm pc (zi M) b sb a (by simpa) far (cost _ (zi M))
  obtain ⟨p,h⟩ := cradle_cyclic_product_control pm pc hm b sb (b m) (sb m hm) (sep _ hm) (cost _ hm)
  have pos := kp M
  have w : D M b 0 a / D M b m (b m) ≤ Real.exp (200200+16*C) := by
    have r : Real.log (D M b 0 a / D M b m (b m)) ≤ 200200+16*C := by
      rw [Real.log_div p0.ne' p.ne']
      linarith only [(abs_le.mp h0).2,(abs_le.mp h).1]
    exact (Real.log_le_iff_le_exp (div_pos p0 p)).mp r
  have step : (1+|(m:ℝ)|)*D M b m a ≤ 256*D M b 0 a := by
    by_cases z : m=0
    · subst m;rw [Int.cast_zero,abs_zero];linarith
    have mem := mem_erase.mpr ⟨z,hm⟩
    have large := CradleCard.floor (zi M) mem
    rw [rr hm,Int.cast_zero,zero_sub] at large
    have bound : |a-b m- -(m:ℝ)| ≤ 2 := by
      rw [show a-b m- -(m:ℝ)=a-(b m-m) by ring]
      exact (abs_sub _ _).trans (by linarith only [sa,sb m hm])
    have l := diff M (-(m:ℝ)) (a-b m- -(m:ℝ))
    rw [add_sub_cancel] at l
    have q := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (S M (-(m:ℝ))) (S M (a-b m))) pos.le
    rw [abs_sub_comm] at q
    have r : 1+|(m:ℝ)| ≤ 32*(K M*|S M (a-b m)|) := by
      linarith only [large,bound,l,q,far _ mem]
    have s : K M*|S M (a-b 0)| ≤ 8 := by
      have b0 : |b 0| ≤ 1 := by simpa using sb 0 (zi M)
      linarith only [sine M (a-b 0),abs_sub a (b 0),b0,sa]
    have e : |S M (a-b m)| * D M b m a=|S M (a-b 0)| * D M b 0 a :=
      (mul_prod_erase _ (fun j => |S M (a-b j)|) hm).trans
        (mul_prod_erase _ (fun j => |S M (a-b j)|) (zi M)).symm
    have pn : 0 ≤ D M b m a := prod_nonneg (fun _ _ => abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right r pn,congrArg (fun v => K M*v) e,
      mul_le_mul_of_nonneg_right s p0.le]
  have id : |CradleCard.card M a b m|=D M b m a/D M b m (b m) := by
    rw [CradleCard.card,prod_div_distrib,abs_div,abs_prod,abs_prod]
    rfl
  rw [id,←mul_div_assoc]
  exact (div_le_div_of_nonneg_right step p.le).trans (by
    rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left w (by norm_num))
