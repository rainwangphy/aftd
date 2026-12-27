import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousWeightedReset

/-!
# condorcet_oblivious_robust_lags

Topic: social_choice   Node: 6a65e8145233

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

Given reals 9/25<h<1 and m>0, there exist a finite set s of natural numbers, nonnegative weights w on all natural numbers with sum one over s, and η>0 as follows. Take any real sequences p,q and any real e in [0,η]. Assume p_0=h, q_0=0, 0≤p_n≤h, |q_n|≤1, and (m p_n)^4 ≤ (2/125)^n+5e for every n. Write c_n for the sum of q_i p_(n−i) from i zero through n. For all natural n assume |q_(n+1)+c_n−c_(n+1)−(1−h)(p_(n+1)−h p_n)|≤2(n+1)^2 e. Then the sum over i in s of w_i q_(i+1) is at most −η.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_robust_lags
    (h m : ℝ) (hp : 9/25 < h) (hl : h < 1) (hm : 0 < m) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ s, w i = 1) ∧
      ∀ (p q : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ η → p 0 = h → q 0 = 0 →
        (∀ n, 0 ≤ p n ∧ p n ≤ h) → (∀ n, |q n| ≤ 1) →
        (∀ n : ℕ, (m*p n)^4 ≤ (2/125:ℝ)^n + 5*e) →
        (∀ n : ℕ, |q (n+1) + (∑ i ∈ range (n+1), q i * p (n-i)) -
          (∑ i ∈ range (n+2), q i * p (n+1-i)) - (1-h)*(p (n+1)-h*p n)| ≤
          2*((n:ℝ)+1)^2*e) →
        (∑ i ∈ s, w i * q (i+1)) ≤ -η := by
  classical
  have h0 : 0 < h := by linarith
  let X := ℕ → Set.Icc (0:ℝ) h × Set.Icc (-1:ℝ) 1
  let P (x : X) (n : ℕ) := (x n).1.val
  let Q (x : X) (n : ℕ) := (x n).2.val
  let good (e : ℝ) (x : X) := P x 0 = h ∧ Q x 0 = 0 ∧
    (∀ n : ℕ, (m*P x n)^4 ≤ (2/125:ℝ)^n + 5*e) ∧
    (∀ n : ℕ, |Q x (n+1) + (∑ i ∈ range (n+1), Q x i * P x (n-i)) -
      (∑ i ∈ range (n+2), Q x i * P x (n+1-i)) - (1-h)*(P x (n+1)-h*P x n)| ≤
      2*((n:ℝ)+1)^2*e)
  have all_cl {r : (ℝ × X) → ℕ → Prop} (a : ∀ n, IsClosed {z | r z n}) :
      IsClosed {z | ∀ n, r z n} := by
    rw [show {z | ∀ n, r z n} = ⋂ n, {z | r z n} from by ext z; simp]
    exact isClosed_iInter a
  have closed : IsClosed {z : ℝ × X | good z.1 z.2} := by
    unfold good P Q
    refine IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ continuous_const)
        (IsClosed.and (all_cl fun n => isClosed_le ?_ ?_)
          (all_cl fun n => isClosed_le ?_ ?_))) <;> fun_prop
  let I := {x : X // good 0 x}
  have ex : ∃ (s : Finset ℕ) (w : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ s, w i = 1) ∧ ∀ x : I, (∑ i ∈ s, w i * Q x.val (i+1)) ≤ -δ := by
    by_cases hi : Nonempty I
    case neg =>
      exact ⟨{0}, fun _ => 1, 1, zero_lt_one, fun _ => zero_le_one,
        by simp, fun x => (hi ⟨x⟩).elim⟩
    let pp (n : ℕ) : I →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => P x.val n,continuous_subtype_val.comp
        (((continuous_apply n).comp (continuous_subtype_val : Continuous (fun y : I => y.val))).fst)⟩ (2*1)
      (BoundedContinuousFunction.dist_le_two_norm' (C:=1) (fun x => by
        change ‖(x.val n).1.val‖ ≤ (1:ℝ)
        rw [Real.norm_eq_abs,abs_of_nonneg (x.val n).1.property.1]
        exact (x.val n).1.property.2.trans hl.le))
    let qq (n : ℕ) : I →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => Q x.val n,continuous_subtype_val.comp
        (((continuous_apply n).comp (continuous_subtype_val : Continuous (fun y : I => y.val))).snd)⟩ (2*1)
      (BoundedContinuousFunction.dist_le_two_norm' (C:=1) (fun x => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (x.val n).2.property))
    have pp0 : pp 0 = h • (1 : I →ᵇ ℝ) := by
      ext x
      change P x.val 0 = h * 1
      rw [mul_one]
      exact x.property.1
    have qq0 : qq 0 = 0 := by ext x; exact x.property.2.1
    have rp : 1/h < 25/9 := (div_lt_iff₀ h0).mpr (by linarith)
    refine condorcet_oblivious_weighted_reset h (25/9) (1/m) h0 hl rp pp qq pp0 qq0
      (fun n x => (x.val n).1.property) ?_ ?_ ?_
    · intro n
      have dp : 0 < (25/9:ℝ)^n := by positivity
      rw [← le_div_iff₀ dp,BoundedContinuousFunction.norm_le (by positivity)]
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ pp n x from (x.val n).1.property.1),
        le_div_iff₀ dp,le_div_iff₀ hm]
      have small : (m*pp n x)^4 ≤ (2/125:ℝ)^n := by
        change (m * P x.val n)^4 ≤ _
        simpa only [mul_zero,add_zero] using x.property.2.2.1 n
      have u : (m*pp n x*((25/9:ℝ)^n))^4 ≤ 1^4 := by
        rw [mul_pow,← pow_mul,Nat.mul_comm n 4,pow_mul,one_pow]
        refine (mul_le_mul_of_nonneg_right small (by positivity)).trans ?_
        rw [← mul_pow]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have nn : 0 ≤ pp n x := (x.val n).1.property.1
      have v := (pow_le_pow_iff_left₀ (by positivity) zero_le_one (by decide : (4:ℕ) ≠ 0)).mp u
      linarith only [v]
    · intro n
      apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
      intro x
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (x.val n).2.property
    · intro n
      ext x
      have r := x.property.2.2.2 n
      rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at r
      have ev (v : I →ᵇ ℝ) : v x = BoundedContinuousFunction.evalCLM ℝ x v := rfl
      rw [ev,ev]
      simp only [map_sub,map_add,map_sum,map_smul]
      exact r
  obtain ⟨s,w,δ,hd,hw,hs,hq⟩ := ex
  let B := {z : ℝ × X | good z.1 z.2 ∧ -z.1 ≤ ∑ i ∈ s, w i * Q z.2 (i+1)}
  have bc : IsClosed B := IsClosed.and closed
    (isClosed_le (by fun_prop) (by unfold Q; fun_prop))
  have cl := isClosedMap_fst_of_compactSpace B bc
  have z : (0:ℝ) ∉ Prod.fst '' B := by
    rintro ⟨⟨e,x⟩,hx,eq⟩
    change e = 0 at eq
    subst e
    have a := hq ⟨x,hx.1⟩
    have b : -(0:ℝ) ≤ ∑ i ∈ s, w i * Q x (i+1) := hx.2
    change (∑ i ∈ s, w i * Q x (i+1)) ≤ -δ at a
    linarith
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp cl.isOpen_compl 0 z
  refine ⟨s,w,r/2,by positivity,hw,hs,?_⟩
  intro p q e he he' p0 q0 pb qb decay recu
  let x (n : ℕ) : Set.Icc (0:ℝ) h × Set.Icc (-1:ℝ) 1 :=
    (⟨p n,pb n⟩,⟨q n,abs_le.mp (qb n)⟩)
  have gx : good e x := ⟨p0,q0,decay,recu⟩
  have gx' : good (r/2) x := by
    refine ⟨p0,q0,fun n => (gx.2.2.1 n).trans ?_, fun n => (gx.2.2.2 n).trans ?_⟩
    · gcongr
    · gcongr
  by_contra! bad
  have mem : r/2 ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith
  exact ball mem ⟨(r/2,x),⟨gx',bad.le⟩,rfl⟩
