import AFTD.Prelude
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.Physics.CradleSeparatedRepairedWaveFit
import AFTD.Kb.Physics.CradleCyclicCardinalDecay
import AFTD.Kb.Physics.CradlePolynomialTrialWindows
import AFTD.Kb.Physics.CradleRepairedSplitTrial
import AFTD.Kb.Physics.CradleRepairedWaveFit
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_three_gap_trial_windows

Topic: classical_mechanics   Node: 7ef8c7584a58

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

For the three-gap harmonic rule with at most one exception and M≥4, let K=2M+1. Given a polynomial P of degree ≤i and carrier polynomials through ±M with the direct or reflected degree bounds and the two direct zeros, there are coefficients and a splitting into polynomials R,T of degrees ≤i and ≤n−i. Both negative test values of P are preserved by R. The signed difference is P minus the fitted sum. For any window of length L≥K² with the stated discrepancy, repair and cosine errors, the sum of squared errors is ≤10⁴⁴e²L/√K, where e bounds the cardinal constant. Each coefficient satisfies (1+|m|)³cₘ⁴≤(10000e)⁴.
-/

section
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 3800

namespace CradleTightFit
open Real CradleCard CradleFit CradleSplit
noncomputable section
variable {M : ℕ} {e : ℝ} {c : ℤ → ℝ}

def trim (M : ℕ) (c : ℤ → ℝ) (j : ℤ) :=
  if j= -(M:ℤ) ∨ j=(M:ℤ) then 0 else c j

lemma decay (pe : 1 ≤ e)
    (hc : ∀ j ∈ I M, (1+|(j:ℝ)|)*|c j| ≤ e) (j) (hj : j ∈ I M) :
    (1+|(j:ℝ)|)^3*(c j)^4 ≤ (10000*e)^4 := by
  have pr : 0 ≤ e := by linarith
  have q := pow_le_pow_left₀ (by positivity : 0 ≤ (1+|(j:ℝ)|)*|c j|) (hc j hj) 4
  rw [mul_pow,Even.pow_abs (by decide : Even 4)] at q
  apply le_trans _ (q.trans (pow_le_pow_left₀ pr (by linarith) 4))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [abs_nonneg (j:ℝ)]) (by decide))
    (by positivity)

lemma mass (pe : 1 ≤ e)
    (hc : ∀ j ∈ I M, (1+|(j:ℝ)|)*|c j| ≤ e) :
    ∑ j ∈ I M, |c j| ≤ (80000*e)*√(K M) := by
  have p : 0 ≤ e := by linarith
  have u := CradleSample.mass (M:=M) (by positivity : 0 ≤ 10000*e) c (decay pe hc)
  have r1 := Real.one_le_sqrt.mpr (show 1 ≤ K M by unfold K;linarith)
  have sr := Real.sq_sqrt (kp M).le
  have r : CradleSample.root ((M:ℝ)+1) ≤ √(K M) := by
    unfold CradleSample.root
    exact Real.sqrt_le_sqrt ((Real.sqrt_le_sqrt (show (M:ℝ)+1 ≤ K M by unfold K;linarith)).trans
      (by nlinarith))
  apply u.trans
  linarith only [mul_le_mul_of_nonneg_left r p]

lemma cut {Z F : ℤ → ℝ} (pe : 1 ≤ e)
    (hc : ∀ j ∈ I M, (1+|(j:ℝ)|)*|c j| ≤ e) (sf : ∀ j, |F j| ≤ 1)
    (hz : ∀ j ∈ I M, j ≠ -(M:ℤ) → j ≠ (M:ℤ) → |Z j-F j| ≤ 1/K M) :
    |(∑ j ∈ I M, trim M c j*Z j) - ∑ j ∈ I M, c j*F j| ≤
      100000*e/√(K M) := by
  have pk := kp M
  have pos : 0 ≤ e := by linarith
  have endpt (j : ℤ) (hj : j ∈ I M) (h : j= -(M:ℤ) ∨ j=(M:ℤ)) :
      |c j*F j| ≤ 2*e/K M := by
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (sf j)).trans
    rw [le_div_iff₀ pk]
    have d : |(j:ℝ)|=(M:ℝ) := by rcases h with rfl|rfl <;> simp
    have q := hc j hj
    rw [d] at q
    unfold K
    linarith only [q,abs_nonneg (c j)]
  have hh (j : ℤ) (hj : j ∈ I M) :
      |trim M c j*Z j-c j*F j| ≤ |c j|/K M+
        (if j= -(M:ℤ) then 2*e/K M else 0)+(if j=(M:ℤ) then 2*e/K M else 0) := by
    have a : 0 ≤ |c j|/K M := by positivity
    have b : 0 ≤ 2*e/K M := by positivity
    by_cases u : j= -(M:ℤ)
    · rw [trim,if_pos (Or.inl u),zero_mul,zero_sub,abs_neg,if_pos u]
      split <;> linarith only [endpt _ hj (.inl u),a,b]
    by_cases v : j=(M:ℤ)
    · rw [trim,if_pos (Or.inr v),zero_mul,zero_sub,abs_neg,if_neg u,if_pos v]
      linarith only [endpt _ hj (.inr v),a]
    rw [trim,if_neg (not_or.mpr ⟨u,v⟩),if_neg u,if_neg v,add_zero,add_zero,←mul_sub,abs_mul]
    simpa only [←mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left (hz _ hj u v) (abs_nonneg (c j))
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hh).trans
  have u : -(M:ℤ) ∈ I M := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have v : (M:ℤ) ∈ I M := mem_Icc.mpr ⟨by omega,le_rfl⟩
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq' _ _,sum_ite_eq' _ _,if_pos u,if_pos v,
    ←sum_div,←add_div,←add_div]
  have r1 := Real.one_le_sqrt.mpr (show 1 ≤ K M by unfold K;linarith)
  have w : ∑ j ∈ I M, |c j| + 2*e+2*e ≤ 100000*e*√(K M) := by
    linarith only [mass pe hc,mul_le_mul_of_nonneg_left r1 pos,pos]
  rw [div_le_div_iff₀ pk (Real.sqrt_pos.mpr pk)]
  apply (mul_le_mul_of_nonneg_right w (Real.sqrt_nonneg _)).trans
  rw [mul_assoc,Real.mul_self_sqrt pk.le]

lemma point {a v θ p : ℝ} (pe : 1 ≤ e)
    (b Z : ℤ → ℝ) (hc : ∀ j ∈ I M, (1+|(j:ℝ)|)*|c j| ≤ e)
    (hp : |p-signal θ a v| ≤ 1/K M)
    (hz : ∀ j ∈ I M, j ≠ -(M:ℤ) → j ≠ (M:ℤ) → |Z j-signal θ (b j) v| ≤ 1/K M) :
    (p - ∑ j ∈ I M, trim M c j*Z j)^2 ≤
    2*‖E (a*v) - row M c b v‖^2 + 10^12*e^2/K M := by
  have pk := kp M
  have r0 := Real.sqrt_pos.mpr pk
  have r1 := Real.one_le_sqrt.mpr (show 1 ≤ K M by unfold K;linarith)
  have sr := Real.sq_sqrt pk.le
  have h1 : |p-signal θ a v| ≤ e/√(K M) := hp.trans (by
    apply le_trans (div_le_div_of_nonneg_right pe pk.le)
    exact div_le_div_of_nonneg_left (by linarith) r0 (by nlinarith))
  let x := ∑ j ∈ I M, trim M c j*Z j
  let y := ∑ j ∈ I M, c j*signal θ (b j) v
  let B := ‖E (a*v) - row M c b v‖
  have h2 : |signal θ a v-y| ≤ B := by
    simpa only [one_mul,Complex.ofReal_one] using project (M:=M) c b 1 a v θ
  have h3 : |x-y| ≤ 100000*e/√(K M) :=
    cut pe hc (F:=fun j => signal θ (b j) v) (fun _ => Real.abs_cos_le_one _) hz
  have h : |p-x| ≤ B + (200000*e)/√(K M) := by
    have hm := (abs_sub_le p (signal θ a v) x).trans (add_le_add h1
      ((abs_sub_le _ y _).trans (add_le_add h2 (show |y-x| ≤ 100000*e/√(K M) by rwa [abs_sub_comm]))))
    apply hm.trans
    rw [show e/√(K M)+(B+100000*e/√(K M))=B+100001*e/√(K M) by ring]
    gcongr
    norm_num
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  have hm := sq_nonneg (B-(200000*e)/√(K M))
  have hh : (p-x)^2 ≤ 2*B^2 + 2*((200000*e)/√(K M))^2 := by linarith only [hs,hm]
  rw [div_pow,sr,mul_pow,←mul_div_assoc] at hh
  exact hh.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right
    (by linarith only [sq_nonneg e]) pk.le))

end
end CradleTightFit

open CradleFit CradleCard

theorem cradle_three_gap_padded_trial {M : ℕ} {e a : ℝ}
    (pM : 4 ≤ M) (pe : 1 ≤ e) (sa : |a| ≤ 1)
    (β b : ℤ → ℝ)
    (same : ∀ j ∈ CradleCard.I M, j ≠ -(M:ℤ) → j ≠ (M:ℤ) → b j=β j)
    (sb : ∀ j ∈ CradleCard.I M, |b j-(j:ℝ)| ≤ 1)
    (rng : ∀ j ∈ CradleCard.I M, |b j| ≤ (M:ℝ)+1/2)
    (sep : ∀ i ∈ CradleCard.I M, ∀ j ∈ (CradleCard.I M).erase i, CradleCard.S M (b i-b j) ≠ 0)
    (dec : ∀ j ∈ CradleCard.I M, (1+|(j:ℝ)|) * |CradleCard.card M a b j| ≤ e) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    ∃ c : ℤ → ℝ,
      (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m)^4 ≤ (10000*e)^4) ∧
      ∀ (S : Finset ℕ) (d v θ p : ℕ → ℝ) (Z : ℕ → ℤ → ℝ),
        let L := (S.card:ℝ)
        K^2 ≤ L → (∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) →
        (∀ k ∈ S, |v k| ≤ 3/2) →
        ((S.filter (fun k => v k ≠ d k)).card:ℝ) ≤ 10^25*Real.sqrt L →
        (∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
          |((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
            (y-x)*L| ≤ 8000*Real.sqrt L) →
        (∀ k ∈ S, |p k-Real.cos (θ k+2*Real.pi*a*v k)| ≤ 1/K) →
        (∀ k ∈ S, ∀ j ∈ J, |Z k j-Real.cos (θ k+2*Real.pi*β j*v k)| ≤ 1/K) →
        (∑ k ∈ S, (p k-∑ j ∈ J, c j*Z k j)^2) ≤ 10^44*e^2*L/Real.sqrt K := by
  intro K J
  let c := CradleCard.card M a b
  have fit := (cradle_separated_repaired_wave_fit pM pe (by norm_num : (1:ℝ)≤10^25)
    sa b sb rng sep dec).2
  refine ⟨CradleTightFit.trim M c,?_,?_⟩
  · intro j hj
    unfold CradleTightFit.trim
    split
    · simp;positivity
    exact CradleTightFit.decay pe dec j hj
  intro S d v θ p Z L hl hd hv he hcnt hp hz
  have pk : 0 < K := by unfold K;positivity
  have k1 : 1 ≤ K := by unfold K;linarith
  have r1 := Real.one_le_sqrt.mpr k1
  have pr := Real.sqrt_pos.mpr pk
  have sr := Real.sq_sqrt pk.le
  have pl : 0 ≤ L := by positivity
  have aux : 0 ≤ e^2*L := by positivity
  have h (k) (hk : k ∈ S) :
      (p k - ∑ j ∈ J, CradleTightFit.trim M c j*Z k j)^2 ≤
        2*‖CradleFit.E (a*v k)-CradleSplit.row M c b (v k)‖^2+10^12*e^2/K := by
    apply CradleTightFit.point (M:=M) (v:=v k) (θ:=θ k) (a:=a) pe b (Z k) dec (hp k hk)
    intro j hj u w
    rw [same j hj u w]
    exact hz k hk j hj
  have hm := sum_le_sum h
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hm
  have hfit : (∑ k ∈ S, ‖CradleFit.E (a*v k)-CradleSplit.row M c b (v k)‖^2) ≤
      10^41*e^2*L/Real.sqrt K := by
    have u := fit S d v hl hd hv he (fun x y hx hy hy' =>
      (hcnt x y hx hy hy').trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)))
    unfold CradleSplit.row CradleFit.E
    norm_num at u ⊢
    exact u
  apply hm.trans
  change 2*_ + L*_ ≤ _
  apply (add_le_add (mul_le_mul_of_nonneg_left hfit (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (show 0 ≤ 10^12*e^2 by positivity) pr (by nlinarith)) pl)).trans
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [aux]) pr.le
end

open Finset Polynomial
set_option maxHeartbeats 4300000
set_option maxRecDepth 3800

theorem cradle_three_gap_trial_windows {M n i : ℕ} {τ e u : ℝ}
    (pM : 4 ≤ M) (hi : i ≤ n) (pe : 1 ≤ e) (big : 256*Real.exp (200200+16*10^8) ≤ e)
    (pt : 0 ≤ τ) (st : τ ≤ 1)
    (b : ℤ → ℝ) (P : Polynomial ℝ) (dp : P.natDegree ≤ i) (Q : ℤ → Polynomial ℝ)
    (r : ℤ → ℕ)
    (ok : ∀ j ∈ CradleSmallTurn.inner M, CradleSmallTurn.rule τ (fun j => r j) j)
    (exc : ((CradleSmallTurn.inner M).filter (fun j => (r j:ℤ) ≠ CradleSmallTurn.step τ j)).card ≤ 1)
    (b0 : b 0=(1-τ)/CradleSmallTurn.A)
    (be : ∀ j ∈ CradleSmallTurn.inner M, b j=((CradleSmallTurn.k j:ℝ)-(r j:ℝ)-τ)/CradleSmallTurn.A)
    (rows : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ),
      (r j=0 ∧ (Q j).natDegree ≤ i ∧ (Q j).eval (-u)=0 ∧ (Q j).eval (-(2*u))=0) ∨
      (r j=1 ∧ (Q j).natDegree ≤ n-i)) :
    let a := -τ/CradleSmallTurn.A
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    ∃ (c : ℤ → ℝ) (R T : Polynomial ℝ),
      (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m)^4 ≤ (10000*e)^4) ∧
      R.natDegree ≤ i ∧ T.natDegree+i ≤ n ∧ R.eval (-u)=P.eval (-u) ∧
      R.eval (-(2*u))=P.eval (-(2*u)) ∧
      (∀ x : ℝ, R.eval x=P.eval x-∑ j ∈ J, (if r j=0 then c j else 0)*(Q j).eval x) ∧
      (∀ (x : ℝ) (l : ℕ), R.eval x-(-1:ℝ)^l*T.eval x =
        P.eval x-∑ j ∈ J, c j*((-1:ℝ)^(r j*l)*(Q j).eval x)) ∧
      ∀ (S : Finset ℕ) (d v θ Y : ℕ → ℝ) (l : ℕ → ℕ),
        let L := (S.card:ℝ)
        K^2 ≤ L → (∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) →
        (∀ k ∈ S, |v k| ≤ 3/2) →
        ((S.filter (fun k => v k ≠ d k)).card:ℝ) ≤ 10^25*Real.sqrt L →
        (∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
          |((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
            (y-x)*L| ≤ 8000*Real.sqrt L) →
        (∀ k ∈ S, |P.eval (Y k)-Real.cos (θ k+2*Real.pi*a*v k)| ≤ 1/K) →
        (∀ k ∈ S, ∀ j ∈ J, |(-1:ℝ)^(r j*l k)*(Q j).eval (Y k)-
          Real.cos (θ k+2*Real.pi*b j*v k)| ≤ 1/K) →
        (∑ k ∈ S, (R.eval (Y k)-(-1:ℝ)^(l k)*T.eval (Y k))^2) ≤ 10^44*e^2*L/Real.sqrt K := by
  intro a K J
  let z := fun j => (r j:ℤ)
  let β := CradleSmallTurn.freq M τ z
  have sa : |a| ≤ 1 := by
    rw [show a= -τ/CradleSmallTurn.A by rfl,abs_div,abs_neg,abs_of_nonneg pt,
      abs_of_pos CradleSmallTurn.pa,div_le_iff₀ CradleSmallTurn.pa]
    linarith only [st,CradleSmallTurn.ap.1]
  obtain ⟨sb,far,sep,cost⟩ := cradle_three_gap_carrier_grid pM τ pt st z ok exc
  have same (j) (hj : j ∈ CradleCard.I M) (lo : j ≠ -(M:ℤ)) (up : j ≠ (M:ℤ)) :
      β j=b j := by
    unfold β CradleSmallTurn.freq
    rw [if_neg lo,if_neg up]
    split
    · rename_i h;rw [h,b0]
    rename_i h
    rw [CradleCard.I,mem_Icc] at hj
    rw [be j (by rw [CradleSmallTurn.inner,mem_erase,mem_Ioo];omega)]
    simp only [z,Int.cast_natCast]
    <;> rfl
  have rng (j) (hj : j ∈ CradleCard.I M) : |β j| ≤ (M:ℝ)+1/2 := by
    obtain ⟨l,h⟩ := CradleSmallTurn.distance pM pt st ok hj
    change |CradleSmallTurn.freq M τ z j| ≤ _
    rw [abs_le]; constructor <;> linarith
  have ne (i) (hi : i ∈ CradleCard.I M) (j) (hj : j ∈ (CradleCard.I M).erase i) :
      CradleCard.S M (β i-β j) ≠ 0 := by
    have u : 1/4 ≤ CradleCard.K M*|CradleCard.S M (β i-β j)| := sep i hi j hj
    intro h
    rw [h,abs_zero,mul_zero] at u
    norm_num at u
  have dec (j) (hj : j ∈ CradleCard.I M) :
      (1+|(j:ℝ)|)*|CradleCard.card M a β j| ≤ e :=
    (cradle_cyclic_cardinal_decay (C:=10^8) pM (by norm_num) sa β sb far sep cost j hj).trans big
  obtain ⟨c,hc,fit⟩ := cradle_three_gap_padded_trial pM pe sa b β same sb rng ne dec
  let A := ∑ j ∈ J, Polynomial.C (if r j=0 then c j else 0)*Q j
  let R := P-A
  let T := ∑ j ∈ J, Polynomial.C (if r j=0 then 0 else c j)*Q j
  have dA : A.natDegree ≤ i := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rcases rows j hj with h|h
    · exact (natDegree_C_mul_le _ _).trans h.2.1
    simp [h.1]
  have dT : T.natDegree ≤ n-i := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rcases rows j hj with h|h
    · simp [h.1]
    exact (natDegree_C_mul_le _ _).trans h.2
  have val (x : ℝ) : R.eval x = P.eval x-∑ j ∈ J, (if r j=0 then c j else 0)*(Q j).eval x := by
    simp only [R,A,eval_sub,eval_finsetSum,eval_mul,eval_C]
  have zeroes (x : ℝ) (hx : x= -u ∨ x= -(2*u)) : R.eval x=P.eval x := by
    rw [val,sub_eq_self]
    refine sum_eq_zero fun j hj => ?_
    rcases rows j hj with ⟨s,_,ea,eb⟩|⟨s,_⟩
    · rcases hx with rfl|rfl
      · rw [ea,mul_zero]
      rw [eb,mul_zero]
    simp [s]
  have gap (x : ℝ) (l : ℕ) : R.eval x-(-1:ℝ)^l*T.eval x =
      P.eval x-∑ j ∈ J, c j*((-1:ℝ)^(r j*l)*(Q j).eval x) := by
    rw [val,sub_sub]
    simp only [T,eval_finsetSum,eval_mul,eval_C,mul_sum,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rcases rows j hj with h|h
    · simp [h.1]
    simp [h.1]
    ring
  refine ⟨c,R,T,hc,(natDegree_sub_le _ _).trans (max_le dp dA),by omega,zeroes _ (Or.inl rfl),
    zeroes _ (Or.inr rfl),val,gap,?_⟩
  intro S d v θ Y l L hl hd hv he hcnt hp hz
  let Z := fun (k : ℕ) (j : ℤ) => (-1:ℝ)^(r j*l k)*(Q j).eval (Y k)
  simp_rw [gap]
  exact fit S d v θ (fun k => P.eval (Y k)) Z hl hd hv he hcnt hp hz
