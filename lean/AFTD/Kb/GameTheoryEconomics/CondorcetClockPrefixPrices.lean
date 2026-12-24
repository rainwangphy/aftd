import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixCompression

/-!
# condorcet_clock_prefix_prices

Topic: social_choice   Node: 5b46612013f8

Provenance: helper lemma. OP-4157, IN-2704. Direct finite prefix comparison for condorcet_clock_mixed_envelope. See state/campaigns/condorcet_four_tools/clock_band.md. Experiments 77062, 77108 and the explicit polynomial test clock_earlier.py.

Take four clock columns with no-ring mass x starting at one, lower mass z nondecreasing between zero and x, and x moving a fraction h toward z each tick for 0<h≤10⁻⁶. Write Z for the accumulated sum of h times the difference of their products. There is a constant replacement c matching the endpoint with 0≤c≤z at the endpoint. For every vector m above c the decrease of ClockPrefix.value from the initial state to the endpoint with m fixed dominates 12(1−h)³ Z. If every final x is at least .58 then scaling to total .50015 including the terminal product leaves fast share at most .418.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset
namespace ClockPrefix
noncomputable section
set_option maxHeartbeats 4000000

abbrev V := Fin 4 → ℝ

def tooth (a b c d e f : ℝ) := 2*a*b*c + (a+d)*(b+e)*(c+f) + 2*d*e*f

def value (x m : V) :=
  (x 0 + m 0)*(x 1 + m 1)*(x 2 + m 2)*(x 3 + m 3) +
  2*(x 0*x 1*x 2*x 3 + x 0*m 1*m 2*m 3 + m 0*x 1*m 2*m 3 +
     m 0*m 1*x 2*m 3 + m 0*m 1*m 2*x 3)

lemma more {t a b c d e f A B C D E F : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ua : t*a ≤ A) (ub : t*b ≤ B) (uc : t*c ≤ C)
    (ud : t*d ≤ D) (ue : t*e ≤ E) (uf : t*f ≤ F) :
    t^3 * tooth a b c d e f ≤ tooth A B C D E F := by
  calc
    _ = tooth (t*a) (t*b) (t*c) (t*d) (t*e) (t*f) := by unfold tooth; ring
    _ ≤ _ := by
      unfold tooth
      have pA := (mul_nonneg ht ha).trans ua
      have pB := (mul_nonneg ht hb).trans ub
      have pC := (mul_nonneg ht hc).trans uc
      have pD := (mul_nonneg ht hd).trans ud
      have pE := (mul_nonneg ht he).trans ue
      have pF := (mul_nonneg ht hf).trans uf
      gcongr

lemma stepCost (h : ℝ) (hp : 0 ≤ h) (hs : h ≤ 1) (x y z m : V)
    (lz : ∀ i, 0 ≤ z i) (zx : z ≤ x) (zm : z ≤ m)
    (move : ∀ i, y i = (1-h)*x i + h*z i) :
    12*(1-h)^3 * (h*((∏ i, x i) - ∏ i, z i)) ≤ value x m - value y m := by
  have t := sub_nonneg.mpr hs
  have lx (i : Fin 4) := (lz i).trans (zx i)
  have sy (i : Fin 4) : (1-h)*x i ≤ y i := by
    rw [move i]
    exact le_add_of_nonneg_right (mul_nonneg hp (lz i))
  have sm (i : Fin 4) : (1-h)*z i ≤ m i := by
    linarith only [zm i,mul_nonneg hp (lz i)]
  have sx (i : Fin 4) : (1-h)*x i ≤ x i := by linarith only [mul_nonneg hp (lx i)]
  have a := more t (lx 1) (lx 2) (lx 3) (lz 1) (lz 2) (lz 3)
    (sx 1) (sx 2) (sx 3) (sm 1) (sm 2) (sm 3)
  have b := more t (lx 0) (lx 2) (lx 3) (lz 0) (lz 2) (lz 3)
    (sy 0) (sx 2) (sx 3) (sm 0) (sm 2) (sm 3)
  have c := more t (lx 0) (lx 1) (lx 3) (lz 0) (lz 1) (lz 3)
    (sy 0) (sy 1) (sx 3) (sm 0) (sm 1) (sm 3)
  have d := more t (lx 0) (lx 1) (lx 2) (lz 0) (lz 1) (lz 2)
    (sy 0) (sy 1) (sy 2) (sm 0) (sm 1) (sm 2)
  have pay (i : Fin 4) : x i - y i = h*(x i-z i) := by rw [move i];ring
  have pay0 (i : Fin 4) := mul_nonneg hp (sub_nonneg.mpr (zx i))
  have four (f : V) : (∏ i, f i) = f 0*f 1*f 2*f 3 := by
    simp [Fin.prod_univ_succ,mul_assoc]
  have split :
      value x m - value y m =
        (x 0-y 0)*tooth (x 1) (x 2) (x 3) (m 1) (m 2) (m 3) +
        (x 1-y 1)*tooth (y 0) (x 2) (x 3) (m 0) (m 2) (m 3) +
        (x 2-y 2)*tooth (y 0) (y 1) (x 3) (m 0) (m 1) (m 3) +
        (x 3-y 3)*tooth (y 0) (y 1) (y 2) (m 0) (m 1) (m 2) := by
    unfold value tooth
    ring
  rw [split,pay,pay,pay,pay,four,four]
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left a (pay0 0)) (mul_le_mul_of_nonneg_left b (pay0 1)))
    (mul_le_mul_of_nonneg_left c (pay0 2))) (mul_le_mul_of_nonneg_left d (pay0 3)))
  exact le_of_eq (by unfold tooth; ring)

lemma terminal (m : V) (lm : ∀ i, 58/100 ≤ m i) :
    value 1 m - value m m ≤ 61 * ∏ i, m i := by
  have four : (∏ i, m i) = m 0*m 1*m 2*m 3 := by
    simp [Fin.prod_univ_succ,mul_assoc]
  obtain ⟨a,ha,ea⟩ := exists_nonneg_add_of_le (lm 0)
  obtain ⟨b,hb,eb⟩ := exists_nonneg_add_of_le (lm 1)
  obtain ⟨c,hc,ec⟩ := exists_nonneg_add_of_le (lm 2)
  obtain ⟨d,hd,ed⟩ := exists_nonneg_add_of_le (lm 3)
  unfold value
  simp only [four,← ea,← eb,← ec,← ed,Pi.one_apply]
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma finish (h Z Y : ℝ) (hs : 1000000*h ≤ 1) (z0 : 0 ≤ Z) (y0 : 0 < Y)
    (pay : 12*(1-h)^3 * Z ≤ 61*Y) :
    (10003/20000)/(Z+Y)*Z ≤ 209/500 := by
  have low : (999999/1000000:ℝ)^3 ≤ (1-h)^3 := by
    gcongr
    linarith
  have q := mul_le_mul_of_nonneg_right low z0
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < Z+Y)).mpr
  linarith only [q,pay,y0]

end
end ClockPrefix
open ClockPrefix

theorem condorcet_clock_prefix_prices
    (h : ℝ) (pos : 0 < h) (small : 1000000*h ≤ 1) (n : ℕ)
    (x z : ℕ → Fin 4 → ℝ)
    (init : ∀ i, x 0 i = 1)
    (bound : ∀ j ≤ n, ∀ i, 0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i ≤ 1)
    (inc : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (step : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let Z := ∑ j ∈ range n, h*((∏ i, x j i) - ∏ i, z j i)
    (∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ z n i ∧
        x n i = ClockPrefix.line h (c i) n) ∧
      ∀ m : Fin 4 → ℝ, c ≤ m → 12*(1-h)^3*Z ≤
        ClockPrefix.value 1 m - ClockPrefix.value (x n) m) ∧
    ((∀ i, 58/100 ≤ x n i) → (10003/20000)/(Z+∏ i, x n i)*Z ≤ 209/500) := by
  have lt : h < 1 := by linarith
  obtain ⟨c,hc,e⟩ := condorcet_clock_prefix_compression h pos lt n x z init bound inc step
  let y (j : ℕ) (i : Fin 4) := ClockPrefix.line h (c i) j
  have yn : y n = x n := funext fun i => (hc i).2.2.symm
  have y0 : y 0 = 1 := funext fun i => by simp [y,line]
  have cy (j : ℕ) : c ≤ y j := by
    intro i
    have ci := (hc i).2.1.trans ((bound n le_rfl i).2.1.trans (bound n le_rfl i).2.2)
    unfold y line
    linarith only [mul_nonneg (pow_nonneg (sub_pos.mpr lt).le j) (sub_nonneg.mpr ci)]
  let Z := ∑ j ∈ range n, h*((∏ i, x j i) - ∏ i, z j i)
  have pay (m : V) (mc : c ≤ m) : 12*(1-h)^3*Z ≤ value 1 m - value (x n) m := by
    have q := mul_le_mul_of_nonneg_left e (by have := sub_pos.mpr lt; positivity : 0 ≤ 12*(1-h)^3)
    refine q.trans ?_
    rw [mul_sum]
    have cmp (j : ℕ) (_ : j ∈ range n) :=
      stepCost h pos.le lt.le (y j) (y (j+1)) c m (fun i => (hc i).1) (cy j) mc
        (fun i => line_next h (c i) j)
    refine (sum_le_sum cmp).trans ?_
    rw [sum_range_sub' (f:=fun j => value (y j) m), y0,yn]
  refine ⟨⟨c,hc,pay⟩,?_⟩
  intro lo
  have nn : 0 ≤ Z := sum_nonneg fun j hj =>
    mul_nonneg pos.le (sub_nonneg.mpr (prod_le_prod
      (fun i _ => (bound j (mem_range.mp hj).le i).1)
      (fun i _ => (bound j (mem_range.mp hj).le i).2.1)))
  have px : 0 < ∏ i, x n i := prod_pos fun i _ => (by linarith [lo i])
  exact finish h Z _ small nn px ((pay (x n) (yn ▸ cy n)).trans (terminal (x n) lo))
