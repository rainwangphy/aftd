import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# condorcet_rank_pooled_prices

Topic: social_choice   Node: d240c7f5e902

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate approach to condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/pooled.md. Background on opposition in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

Let i,j be natural lists with i k+j k at most four on the first n indices and let p be nonnegative weights there of total one. Suppose the p-weighted means of i and j are .756 and 2.8. Let c,d belong to [0,1] with c times the weighted mean of RankPool.U (i k) (j k) equal to .111, and d times the difference between the weighted mean of RankPool.P (j k) and .111 equal to .189. Then log .111 is at most four times the weighted mean of RankPool.credit (i k) (j k) c d, and log .3 is at most four times the weighted mean of RankPool.creditHigh (i k) (j k) c d. These are simultaneous prices for replies in three bands.
-/

namespace RankPool

lemma line {a x : ℝ} (ax : a ≤ x) (x1 : x ≤ 1) (F G : ℝ → ℝ)
    (f : (1-a)*F x = (1-x)*F a+(x-a)*F 1)
    (g : (1-a)*G x = (1-x)*G a+(x-a)*G 1)
    (fa : 0 < F a) (fb : 0 < F 1)
    (l : G a ≤ Real.log (F a)) (r : G 1 ≤ Real.log (F 1)) : G x ≤ Real.log (F x) := by
  rcases x1.eq_or_lt with h|h
  · exact h.symm ▸ r
  have d := sub_pos.mpr (ax.trans_lt h)
  have L := sub_nonneg.mpr ax
  have R := sub_pos.mpr h
  have p : 0 < F x := pos_of_mul_pos_right
    (f.symm ▸ add_pos_of_pos_of_nonneg (mul_pos R fa) (mul_nonneg L fb.le) :
      0 < (1-a)*F x) d.le
  have A := Real.log_le_sub_one_of_pos (div_pos fa p)
  have B := Real.log_le_sub_one_of_pos (div_pos fb p)
  rw [Real.log_div fa.ne' p.ne'] at A
  rw [Real.log_div fb.ne' p.ne'] at B
  have I : (1-x)*(F a/F x)+(x-a)*(F 1/F x)=1-a := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,← f,mul_div_cancel_right₀ _ p.ne']
  apply le_of_mul_le_mul_left _ d
  linarith only [I,g,mul_le_mul_of_nonneg_left (l.trans (sub_le_iff_le_add.mp A)) R.le,
    mul_le_mul_of_nonneg_left (r.trans (sub_le_iff_le_add.mp B)) L]

noncomputable def low (w e : ℝ) := w+(1-w)*((1-e)*(9/14)+e*(7/27))
noncomputable def high (b : ℝ) := 9/14+(1-9/14)*b
noncomputable def bound : ℕ → ℝ
  | 0 => -0.1064
  | 1 => -0.2138
  | 2 => -0.3033
  | 3 => -0.3409
  | _ => -0.3513

noncomputable def lineLow (i : ℕ) (w e : ℝ) := bound i+0.106*w-0.995*e*(1-w)
noncomputable def lineHigh (j : ℕ) (b : ℝ) := -0.3005-0.0048*((j:ℝ)-2.8)+0.409*(b-0.3)

lemma low_pos {w e : ℝ} (hw : 0 < w) (uw : w ≤ 1) (he : 0 ≤ e) (ue : e ≤ 1) :
    0 < low w e := by
  have E := sub_nonneg.mpr ue
  have W := sub_nonneg.mpr uw
  unfold low
  positivity

end RankPool

namespace RankPool
set_option maxHeartbeats 4000000

lemma start (i : ℕ) (hi : i ≤ 4) (d : ℝ) (hd : d=0.6 ∨ d=1) :
    lineLow i (0.47*(7/27)^i) d ≤ Real.log (low (0.47*(7/27)^i) d) := by
  rcases hd with rfl|rfl <;> interval_cases i <;>
    norm_num [lineLow,bound,low] <;> num_ineq

lemma right (j : ℕ) (hj : j ≤ 4) :
    lineHigh j (0.6*(9/14)^j) ≤ Real.log (high (0.6*(9/14)^j)) := by
  interval_cases j <;> norm_num [lineHigh,high] <;> num_ineq

lemma ends (i j : ℕ) (h : i+j ≤ 4) :
    -0.5478-0.032*((i:ℝ)+j-3.556)-0.106*0.111+0.995*0.189 ≤
      (9/14:ℝ)^j*bound i + (1-(9/14:ℝ)^j)*Real.log (9/14) := by
  have H : -(0.44184:ℝ) ≤ Real.log (9/14) := by num_ineq
  have t : i ≤ 4 := by omega
  have hj : j ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | norm_num [bound] <;> linarith only [H]

end RankPool

namespace RankPool

lemma low_line {i : ℕ} (hi : i ≤ 4) (w e : ℝ) (lw : 0.47*(7/27)^i ≤ w) (uw : w ≤ 1)
    (le : 0.6 ≤ e) (ue : e ≤ 1) : lineLow i w e ≤ Real.log (low w e) := by
  let a : ℝ := 0.47*(7/27)^i
  have wp : 0 < w := lt_of_lt_of_le (by positivity) lw
  have K (d : ℝ) (hd : d=0.6 ∨ d=1) : lineLow i w d ≤ Real.log (low w d) := by
    apply line lw uw (fun x => low x d) (fun x => lineLow i x d)
    · unfold low; ring
    · unfold lineLow; ring
    · exact low_pos (by positivity) (lw.trans uw) (by rcases hd with h|h <;> linarith)
        (by rcases hd with h|h <;> linarith)
    · norm_num [low]
    · exact start i hi d hd
    · interval_cases i <;> norm_num [low,lineLow,bound]
  exact line le ue (low w) (lineLow i w) (by unfold low; ring) (by unfold lineLow; ring)
    (low_pos wp uw (by norm_num) (by norm_num)) (low_pos wp uw (by norm_num) le_rfl)
    (K _ (Or.inl rfl)) (K _ (Or.inr rfl))

lemma high_line {j : ℕ} (hj : j ≤ 4) {b : ℝ} (lb : 0.6*(9/14)^j ≤ b) (ub : b ≤ 1) :
    lineHigh j b ≤ Real.log (high b) := by
  apply line lb ub high (lineHigh j)
  · unfold high; ring
  · unfold lineHigh; ring
  · unfold high
    have D : (0:ℝ)<1-9/14 := by norm_num
    positivity
  · norm_num [high]
  · exact right j hj
  · interval_cases j <;> norm_num [high,lineHigh]

noncomputable def P (j : ℕ) : ℝ := (9/14)^j
noncomputable def credit (i j : ℕ) (c d : ℝ) : ℝ :=
  P j * Real.log (low (c*(7/27)^i) d) + (1-P j)*Real.log (9/14)
noncomputable def creditHigh (i j : ℕ) (c d : ℝ) : ℝ :=
  Real.log (high (P j*(d+(1-d)*(c*(7/27)^i))))

lemma point (i j : ℕ) (c d : ℝ) (h : i+j ≤ 4) (lc : 0.47 ≤ c) (uc : c ≤ 1)
    (ld : 0.6 ≤ d) (ud : d ≤ 1) :
    let w := c*(7/27:ℝ)^i;
    -0.5478-0.032*((i:ℝ)+j-3.556)+0.106*(P j*w-0.111)-
      0.995*(P j*d*(1-w)-0.189) ≤ credit i j c d ∧
    -0.3005-0.0048*((j:ℝ)-2.8)+0.409*(P j*w+P j*d*(1-w)-0.3) ≤ creditHigh i j c d := by
  let w := c*(7/27:ℝ)^i
  have wp : 0 ≤ w := mul_nonneg (by linarith) (by positivity)
  have uw : w ≤ 1 := mul_le_one₀ uc (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have Vp : 0 ≤ P j := by unfold P; positivity
  have Vu : P j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have A := mul_le_mul_of_nonneg_left (low_line (i:=i) (by omega) w d
    (mul_le_mul_of_nonneg_right lc (by positivity)) uw ld ud) Vp
  have H := ends i j h
  have Y : 0.6*(9/14)^j ≤ P j*(d+(1-d)*w) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [ld,mul_nonneg (sub_nonneg.mpr ud) wp]) Vp
  have Z : P j*(d+(1-d)*w) ≤ 1 := by
    have J := mul_le_of_le_one_right (sub_nonneg.mpr ud) uw
    exact (mul_le_of_le_one_right Vp (by linarith)).trans Vu
  have B := high_line (j:=j) (by omega) Y Z
  dsimp only
  constructor
  · unfold credit
    unfold lineLow at A
    unfold P w at *
    linarith only [A,H]
  · unfold creditHigh
    unfold lineHigh w at B
    linarith only [B]

end RankPool

open Finset
namespace RankPool

noncomputable def U (i j : ℕ) := P j * (7/27:ℝ)^i

lemma caps (i j : ℕ) (h : i+j ≤ 4) :
    U i j ≤ 1-0.248*i-0.207*j ∧ P j ≤ 1-0.207*j := by
  have hi : i ≤ 4 := by omega
  have hj : j ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | norm_num [P,U]

lemma fractions (n : ℕ) (i j : ℕ → ℕ) (p : ℕ → ℝ) (c d : ℝ)
    (h : ∀ k<n, i k+j k ≤ 4) (hp : ∀ k<n, 0 ≤ p k)
    (tot : (∑ k ∈ range n, p k)=1)
    (mi : (∑ k ∈ range n, p k*i k)=0.756)
    (mj : (∑ k ∈ range n, p k*j k)=2.8)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (A : c*(∑ k ∈ range n, p k*U (i k) (j k))=0.111)
    (B : d*((∑ k ∈ range n, p k*P (j k))-0.111)=0.189) :
    0.47 ≤ c ∧ 0.6 ≤ d := by
  have I : (∑ k ∈ range n, p k*U (i k) (j k)) ≤ 1-0.248*0.756-0.207*2.8 := by
    rw [← tot,← mi,← mj,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum fun k hk => by
      have T := mem_range.mp hk
      linarith only [mul_le_mul_of_nonneg_left (caps _ _ (h k T)).1 (hp k T)]
  have J : (∑ k ∈ range n, p k*P (j k)) ≤ 1-0.207*2.8 := by
    rw [← tot,← mj,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun k hk => by
      have T := mem_range.mp hk
      linarith only [mul_le_mul_of_nonneg_left (caps _ _ (h k T)).2 (hp k T)]
  constructor
  · linarith only [A,mul_le_mul_of_nonneg_left I hc]
  · linarith only [B,mul_le_mul_of_nonneg_left J hd]

end RankPool

open RankPool

theorem condorcet_rank_pooled_prices (n : ℕ) (i j : ℕ → ℕ) (p : ℕ → ℝ) (c d : ℝ)
    (h : ∀ k<n, i k+j k ≤ 4) (hp : ∀ k<n, 0 ≤ p k)
    (tot : (∑ k ∈ range n, p k)=1)
    (mi : (∑ k ∈ range n, p k*i k)=0.756)
    (mj : (∑ k ∈ range n, p k*j k)=2.8)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (A : c*(∑ k ∈ range n, p k*RankPool.U (i k) (j k))=0.111)
    (B : d*((∑ k ∈ range n, p k*RankPool.P (j k))-0.111)=0.189) :
    Real.log 0.111 ≤ 4*∑ k ∈ range n, p k*RankPool.credit (i k) (j k) c d ∧
    Real.log 0.3 ≤ 4*∑ k ∈ range n, p k*RankPool.creditHigh (i k) (j k) c d := by
  obtain ⟨lc,ld⟩ := RankPool.fractions n i j p c d h hp tot mi mj hc.1 hd.1 A B
  have Y : d*((∑ k ∈ range n, p k*RankPool.P (j k))-
      c*(∑ k ∈ range n, p k*RankPool.U (i k) (j k)))=0.189 := by rw [A,B]
  have X : (-0.5478:ℝ) ≤ ∑ k ∈ range n, p k*RankPool.credit (i k) (j k) c d := by
    calc
      _ = -0.5478*(∑ k ∈ range n,p k)
            -0.032*((∑ k ∈ range n,p k*i k)+(∑ k ∈ range n,p k*j k)-3.556*(∑ k ∈ range n,p k))
            +0.106*(c*(∑ k ∈ range n,p k*RankPool.U (i k) (j k))-0.111*(∑ k ∈ range n,p k))
            -0.995*(d*((∑ k ∈ range n,p k*RankPool.P (j k))-c*(∑ k ∈ range n,p k*RankPool.U (i k) (j k)))-
              0.189*(∑ k ∈ range n,p k)) := by rw [Y,A,mi,mj,tot]; norm_num
      _ ≤ _ := by
        simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
        refine sum_le_sum fun k hk => ?_
        have T := mem_range.mp hk
        have W := (RankPool.point _ _ c d (h k T) lc hc.2 ld hd.2).1
        unfold RankPool.U
        linarith only [mul_le_mul_of_nonneg_left W (hp k T)]
  have Z : (-0.3005:ℝ) ≤ ∑ k ∈ range n, p k*RankPool.creditHigh (i k) (j k) c d := by
    calc
      _ = -0.3005*(∑ k ∈ range n,p k)
            -0.0048*((∑ k ∈ range n,p k*j k)-2.8*(∑ k ∈ range n,p k))
            +0.409*(c*(∑ k ∈ range n,p k*RankPool.U (i k) (j k))+
              d*((∑ k ∈ range n,p k*RankPool.P (j k))-c*(∑ k ∈ range n,p k*RankPool.U (i k) (j k)))-
                0.3*(∑ k ∈ range n,p k)) := by rw [Y,A,mj,tot]; norm_num
      _ ≤ _ := by
        simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
        refine sum_le_sum fun k hk => ?_
        have T := mem_range.mp hk
        have W := (RankPool.point _ _ c d (h k T) lc hc.2 ld hd.2).2
        unfold RankPool.U
        linarith only [mul_le_mul_of_nonneg_left W (hp k T)]
  constructor
  · linarith only [X,show Real.log 0.111 ≤ 4 * (-0.5478) by num_ineq]
  · linarith only [Z,show Real.log 0.3 ≤ 4 * (-0.3005) by num_ineq]
