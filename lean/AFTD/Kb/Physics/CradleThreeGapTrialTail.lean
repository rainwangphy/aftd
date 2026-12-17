import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrialCoreTail
import AFTD.Kb.Physics.CradleTrialShiftedWeightBounds
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cradle_three_gap_trial_tail

Topic: classical_mechanics   Node: 71b328f93506

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

Let n/200≤S≤2n, 1≤M≤J and 10⁶⁰MJ≤n. Suppose j≤nYⱼ≤1000j and z,w are nonnegative. Assume nzⱼ≤1 for Yⱼ≤10⁻²⁵ and Yⱼ=Xⱼ, zⱼ≤wⱼ for Yⱼ≥10⁻²⁵. In the core [10⁸J/M,MJ/10⁸] the weights Z=(J/S)z/(Y²+(J/S)²) are at most 10⁸J/(J²+floor(j/2)²). Outside it any polynomial bounded by 10¹² at y² for |y|≤10⁻¹⁹ and of w-energy ≤10¹²¹ at X² has Z-energy ≤10¹²²/(2M+1) at Y².
-/

open Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200
namespace CradleTightScale

lemma upper {n S J j Y z : ℝ} (ps : 0 < S) (hs : S ≤ 2*n) (pj : 0 < J)
    (pp : 0 ≤ j) (bound : j/200 ≤ S*Y) (hz : n*z ≤ 1)
    (pz : 0 ≤ z) :
    (J/S)*z/(Y^2+(J/S)^2) ≤ 10^8*J/(J^2+j^2) := by
  have h : S*z ≤ 2 := by
    linarith only [hz,mul_le_mul_of_nonneg_right hs pz]
  have sq := pow_le_pow_left₀ (by positivity) bound 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [sq,mul_le_mul_of_nonneg_right h (sq_nonneg J),
    mul_le_mul_of_nonneg_right h (sq_nonneg j),sq_nonneg J,sq_nonneg j]

lemma high {X K Y w z : ℝ} (px : 0 < X) (pk : 1 ≤ K) (sm : 10^50*K*X ≤ 1) (py : 1/10^25 ≤ Y)
    (pw : 0 ≤ w) (hz : z ≤ w) :
    X*z/(Y^2+X^2) ≤ w/K := by
  have kp : 0 < K := by linarith
  have yp : 1/10^50 ≤ Y^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) py 2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right sm pw, mul_le_mul_of_nonneg_right yp pw,
    mul_nonneg pw (sq_nonneg X),mul_le_mul_of_nonneg_left hz (mul_pos px kp).le]

lemma energy {n : ℕ} {w X : Fin (n+1) → ℝ} (pw : ∀ j, 0 ≤ w j) (sw : ∑ j, w j=1)
    (Q : Polynomial ℝ)
    (ql : ∀ y : ℝ, |y| ≤ 1/10^19 → |Q.eval (y^2)| ≤ 10^12)
    (qh : ∀ H : Finset (Fin (n+1)), (∀ j ∈ H, 1/10^19 ≤ |X j| ∧ |X j| ≤ 800) →
      (∑ j ∈ H, w j*((Q.eval (X j^2))^2)) ≤ 10^120)
    (top : ∀ j, |X j| ≤ 800) :
    (∑ j, w j*((Q.eval (X j^2))^2)) ≤ 10^121 := by
  let H := (univ : Finset (Fin (n+1))).filter (fun j => 1/10^19 ≤ |X j|)
  rw [←sum_add_sum_compl H]
  have h := qh H (fun j hj => ⟨(mem_filter.mp hj).2,top j⟩)
  have l : (∑ j ∈ Hᶜ, w j*Q.eval (X j^2)^2) ≤ (10^12)^2 := by
    calc
      _ ≤ ∑ j ∈ Hᶜ, w j*(10^12)^2 := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (pw j)
        have a : |X j| ≤ 1/10^19 := le_of_not_ge (fun e =>
          (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,e⟩))
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ql _ a) 2
      _ ≤ ∑ j, w j*(10^12)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => mul_nonneg (pw _) (sq_nonneg _))
      _ = _ := by rw [←sum_mul,sw,one_mul]
  linarith only [h,l]
end CradleTightScale

theorem cradle_three_gap_trial_tail {n : ℕ} {S J M : ℝ}
    (pn : 1 ≤ (n:ℝ)) (ps : (n:ℝ)/200 ≤ S) (hs : S ≤ 2*n)
    (pm : 1 ≤ M) (pj : M ≤ J) (sm : 10^60*M*J ≤ n)
    (X Y w z : Fin (n+1) → ℝ) (pw : ∀ j, 0 ≤ w j) (pz : ∀ j, 0 ≤ z j)
    (loc : ∀ j, (j.val:ℝ) ≤ n*Y j ∧ n*Y j ≤ 1000*j.val)
    (lo : ∀ j, Y j ≤ 1/10^25 → n*z j ≤ 1)
    (hi : ∀ j, 1/10^25 ≤ Y j → Y j=X j ∧ z j ≤ w j) :
    let K := 2*M+1
    let Z := fun j => (J/S)*z j/(Y j^2+(J/S)^2)
    let G := (Finset.univ : Finset (Fin (n+1))).filter
      (fun j => 10^8*J/M ≤ j.val ∧ (j.val:ℝ) ≤ M*J/10^8)
    (∀ j ∈ G, Z j ≤ 10^8*J/(J^2+((j.val/2:ℕ):ℝ)^2)) ∧
    ∀ Q : Polynomial ℝ, (∀ y : ℝ, |y| ≤ 1/10^19 → |Q.eval (y^2)| ≤ 10^12) →
      (∑ j, w j*((Q.eval (X j^2))^2)) ≤ 10^121 →
      (∑ j ∈ Gᶜ, Z j*(Q.eval (Y j^2))^2) ≤ 10^122/K := by
  intro K Z G
  have np : 0 < (n:ℝ) := by linarith
  have sp : 0 < S := by linarith
  have j1 : 1 ≤ J := pm.trans pj
  have jp : 0 < J := by linarith
  have pk : 1 ≤ K := by unfold K;linarith
  have kp : 0 < K := by linarith
  have pZ (j) : 0 ≤ Z j := by unfold Z;have := pz j;positivity
  have yp (j) : 0 ≤ Y j := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans (loc j).1) np
  let H := (univ : Finset (Fin (n+1))).filter (fun j => 1/10^25 ≤ Y j)
  have low (j) (hj : j ∉ H) : Y j ≤ 1/10^25 := le_of_not_ge
    (fun e => hj (mem_filter.mpr ⟨mem_univ _,e⟩))
  have up (j) (hj : j ∉ H) : Z j ≤ 10^8*J/(J^2+(j.val:ℝ)^2) := by
    apply CradleTightScale.upper sp hs jp (Nat.cast_nonneg _) _ (lo _ (low j hj)) (pz _)
    linarith only [mul_le_mul_of_nonneg_right ps (yp j),(loc j).1]
  have high (j) (hj : j ∈ H) : Y j=X j ∧ Z j ≤ w j/K := by
    have h := (mem_filter.mp hj).2
    have sk : 10^50*K*(J/S) ≤ 1 := by
      rw [←mul_div_assoc,div_le_iff₀ sp]
      unfold K
      linarith only [sm,ps,mul_le_mul_of_nonneg_right pm jp.le,jp]
    exact ⟨(hi j h).1,CradleTightScale.high (by positivity) pk sk h (pw j) (hi j h).2⟩
  have tail := cradle_trial_core_tail pm pj Z H pZ up
  constructor
  · intro j hj
    have ji := (mem_filter.mp hj).2.2
    have jh : j ∉ H := by
      intro bad
      have a := (mem_filter.mp bad).2
      linarith only [mul_le_mul_of_nonneg_left a np.le,(loc j).2,sm,ji,np]
    apply (up j jh).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (Nat.div_le_self j.val 2)) _)
  intro Q ql qh
  have sub : Gᶜ ∩ H ⊆ Gᶜ := inter_subset_left
  have diff : Gᶜ \ (Gᶜ ∩ H) = Gᶜ \ H := by ext j; simp
  rw [←sum_sdiff sub,diff]
  have a : (∑ j ∈ Gᶜ \ H, Z j*(Q.eval (Y j^2))^2) ≤ 10^45/K := by
    calc
      _ ≤ ∑ j ∈ Gᶜ \ H, Z j*(10^12)^2 := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (pZ j)
        have l := low j (mem_sdiff.mp hj).2
        have y := ql (Y j) (by rw [abs_of_nonneg (yp j)];linarith)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) y 2
      _ ≤ _ := by
        rw [←sum_mul]
        apply (mul_le_mul_of_nonneg_right tail (sq_nonneg _)).trans
        field_simp
        <;> norm_num <;> unfold K <;> linarith
  have r : (∑ j ∈ Gᶜ ∩ H, Z j*(Q.eval (Y j^2))^2) ≤ 10^121/K := by
    calc
      _ ≤ ∑ j ∈ Gᶜ ∩ H, (w j*(Q.eval (X j^2))^2)/K := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hy,hz⟩ := high j (mem_inter.mp hj).2
        rw [hy,←div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ ≤ _ := by
        rw [←sum_div]
        exact div_le_div_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
            mul_nonneg (pw j) (sq_nonneg _)).trans qh) kp.le
  apply (add_le_add a r).trans
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ kp.le
  norm_num
