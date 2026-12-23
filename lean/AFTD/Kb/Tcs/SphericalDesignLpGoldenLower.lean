import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpEvenTrial
import AFTD.Kb.Tcs.Op4252TransitionInBand
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.Op4252MonicZonalProducts
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spherical_design_lp_golden_lower

Topic: combinatorics   Node: 3da5ea83cb87

Provenance: original. Related work: OP-4252, IN-2598. Below the threshold of Hexagon 2612.00434v1, Theorem 1. The scaling here has strength divided by dimension tending to zero, outside the positive limiting ratio in arXiv:2612.00830.

For every fixed real c > 0 and ε > 0, for all sufficiently large natural n with d=n²+2−floor(c n), the unrestricted spherical design LP supremum at strength 2n divided by the even Fisher number is at least (c+sqrt(c²+4))/2−ε.
-/

open Filter Topology
namespace EvenZonal
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def dimAt (c : ℝ) (n : ℕ) := n^2+2-⌊c*n⌋₊
def L (c a r : ℝ) (n : ℕ) := ((dimAt c n:ℝ)+a*n+r)/(n:ℝ)^2

lemma large {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 5 ≤ dimAt c n ∧ ⌊c*n⌋₊ ≤ n^2+2 := by
  filter_upwards [op4252_transition_in_band c hc] with n hn
  dsimp only [dimAt] at *
  have : 16 ≤ n^2 := by nlinarith [hn.1]
  omega

lemma LL {c : ℝ} (hc : 0 < c) (a r : ℝ) :
    Tendsto (L c a r) atTop (𝓝 1) := by
  have Q : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have U : Tendsto (fun n : ℕ => (⌊c*n⌋₊:ℝ)/n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
  have H := ((Q.mul (tendsto_const_nhds (x:=a) |>.sub U)).add
    ((Q.pow 2).mul_const (2+r))).const_add 1
  simp only [zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at H
  apply H.congr'
  filter_upwards [large hc] with n h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  unfold L dimAt
  rw [Nat.cast_sub h.2.2]
  push_cast
  field_simp
  ring

lemma gap (n d : ℕ) (m z : ℝ) (hn : 3 ≤ n) (hd : 5 ≤ d)
    (h : (d:ℝ) = (n:ℝ)^2+2-m) :
    n * (D d n (z/n) - 1) =
      (m/n - (m/n)^2*(n:ℝ)⁻¹ - 4*(n:ℝ)⁻¹ - 6*((n:ℝ)⁻¹)^2) /
      ((((d:ℝ)+4*n+4)/(n:ℝ)^2)*(((d:ℝ)+2*n+(-2))/(n:ℝ)^2)) + 2*z := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have dp : (5:ℝ) ≤ d := by exact_mod_cast hd
  have p : 0 < (d:ℝ)+4*n+4 := by linarith
  have q : 0 < (d:ℝ)+2*n+(-2) := by linarith
  unfold D R
  push_cast
  rw [show 2*(2*(n:ℝ)+4)+d-4 = d+4*n+4 by ring,
      show 2*((n:ℝ)+1)+d-4 = d+2*n+(-2) by ring]
  field_simp (disch := (first | positivity | linarith))
  rw [h]
  ring

lemma limits {c : ℝ} (hc : 0 < c) (z : ℝ) :
    Tendsto (fun n : ℕ => n * (D (dimAt c n) n (z/n)-1)) atTop (𝓝 (c+2*z)) ∧
    Tendsto (fun n : ℕ => A (dimAt c n) n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => V (dimAt c n) n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => n * b (dimAt c n) (n+1)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => n * b (dimAt c n) n) atTop (𝓝 1) := by
  have Q : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have U : Tendsto (fun n : ℕ => (⌊c*n⌋₊:ℝ)/n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
  have ratio (a r l s : ℝ) :
      Tendsto (fun n => L c a r n / L c l s n) atTop (𝓝 1) := by
    have t := (LL hc a r).div (LL hc l s) one_ne_zero
    rw [div_one] at t
    exact t
  have rel (a r l s : ℝ) (n : ℕ) (hn : 3 ≤ n) :
      L c a r n / L c l s n = ((dimAt c n:ℝ)+a*n+r) / ((dimAt c n:ℝ)+l*n+s) := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    unfold L
    rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ)^2 ≠ 0)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have num := ((U.sub ((U.pow 2).mul Q)).sub (Q.const_mul 4)).sub ((Q.pow 2).const_mul 6)
    have H := (num.div ((LL hc 4 4).mul (LL hc 2 (-2))) (by norm_num)).add_const (2*z)
    norm_num at H
    apply H.congr'
    filter_upwards [large hc] with n hn
    rw [← inv_pow]
    refine (gap n (dimAt c n) (⌊c*n⌋₊:ℝ) z hn.1 hn.2.1 ?_).symm
    unfold dimAt
    rw [Nat.cast_sub hn.2.2]
    push_cast
    rfl
  · apply (ratio 1 (-2) 2 (-2)).congr'
    filter_upwards [large hc] with n hn
    rw [rel _ _ _ _ n hn.1]
    unfold A
    ring
  · have H := (ratio 0 (-1) 1 (-2)).mul (ratio 2 (-2) 2 (-1))
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [large hc] with n hn
    rw [rel _ _ _ _ n hn.1, rel _ _ _ _ n hn.1,div_mul_div_comm]
    unfold V
    ring
  · have H := ((Q.const_add 1).div (LL hc 2 0) one_ne_zero).mul (ratio 1 (-2) 2 (-2))
    norm_num at H
    apply H.congr'
    filter_upwards [large hc] with n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [rel _ _ _ _ n hn.1]
    unfold L b B A
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,div_div_eq_mul_div]
    rw [show 2*((n:ℝ)+1)+dimAt c n-2 = (dimAt c n:ℝ)+2*n by ring,
        show (1+(n:ℝ)⁻¹)*n^2 = n*((n:ℝ)+1) by field_simp]
    ring
  · have H := (LL hc 2 (-2)).inv₀ one_ne_zero |>.mul (ratio 1 (-3) 2 (-4))
    norm_num at H
    apply H.congr'
    filter_upwards [large hc] with n hn
    rw [rel _ _ _ _ n hn.1]
    unfold L b B A
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,inv_div]
    ring
end
end EvenZonal
open Filter Topology EvenZonal
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000

theorem spherical_design_lp_golden_lower (c : ℝ) (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let d := n^2+2-⌊c*n⌋₊
                       (c + Real.sqrt (c^2+4))/2 - ε ≤
                         sSup (spherical_design_lp_values d (2*n)) /
                           (spherical_design_fisher_number d (2*n) : ℝ) := by
  let z := (Real.sqrt (c^2+4)-c)/2
  have sq := Real.sq_sqrt (by positivity : 0 ≤ c^2+4)
  have zp : 0 < z := by
    unfold z
    nlinarith [Real.sqrt_nonneg (c^2+4)]
  have eq : (c+2*z)/(1+z^2) = (c+Real.sqrt (c^2+4))/2 := by
    apply (div_eq_iff (by positivity : 1+z^2 ≠ 0)).mpr
    unfold z
    linear_combination (c - Real.sqrt (c^2+4)) / 8 * sq
  let g (n : ℕ) := D (dimAt c n) n (z/n)
  obtain ⟨gap,Al,Vl,bp,bn⟩ := limits hc z
  have dl : Tendsto g atTop (𝓝 1) := by
    have Q : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have H := (gap.mul Q).add_const 1
    rw [mul_zero,zero_add] at H
    apply H.congr'
    filter_upwards [large hc] with n hn
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    unfold g
    rw [mul_comm (n:ℝ),mul_assoc,mul_inv_cancel₀ np.ne',mul_one,sub_add_cancel]
  have tail := bp.add ((tendsto_const_nhds (x:=z^2)).div bn one_ne_zero)
  rw [div_one] at tail
  have H := ((gap.mul (Al.pow 2)).mul Vl).div (dl.mul tail) (by positivity)
  rw [one_pow,mul_one,mul_one,one_mul,eq] at H
  filter_upwards [large hc,gap.eventually (lt_mem_nhds (by positivity : 0 < c+2*z)),
    H.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn hg he
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have dp : 1 ≤ g n := by
    exact le_of_lt (sub_pos.mp (pos_of_mul_pos_right hg np.le))
  apply le_trans _ (EvenZonal.bound hn.2.1 hn.1 (div_nonneg zp.le np.le) dp)
  apply le_trans (le_of_lt he)
  change n*(g n-1)*A (dimAt c n) n^2*V (dimAt c n) n /
    (g n * (n*b (dimAt c n) (n+1) + z^2/(n*b (dimAt c n) n))) ≤ _
  have ident : n*b (dimAt c n) (n+1) + z^2/(n*b (dimAt c n) n) =
      n * (b (dimAt c n) (n+1) + (z/n)^2 / b (dimAt c n) n) := by
    have := bpos hn.2.1 (by omega : 0 < n)
    field_simp
  rw [ident,mul_left_comm (g n),mul_assoc (n:ℝ),mul_assoc (n:ℝ),
      mul_div_mul_left _ _ np.ne']
