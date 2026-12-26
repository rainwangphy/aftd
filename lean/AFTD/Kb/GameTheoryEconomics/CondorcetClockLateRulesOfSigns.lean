import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFivePrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective

/-!
# condorcet_clock_late_rules_of_signs

Topic: social_choice   Node: c880178a1e79

Provenance: helper lemma. Serves OP-4157 (IN-2762). See state/campaigns/condorcet_four_tools/clock_five.md, experiment 78024.

Conditional result. If all Boolean sign checks of the eight price lists hold (the ordered inequality at both ends of the common survival interval and the terminal budget, for list numbers 0 to 7), then for every time parameter q with 0<q<=1/5, common survival in [.58,1], fast mass in [.24,.42], admissible common readiness and each retention branch there is a price rule, which is the statement ClockFive.covers. The hypothesis on the sign checks is proved separately.
-/

namespace LateSign
open ClockFive ClockExit
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ### Trilinear prices -/
def pl (L : List ℝ) (I : List (Fin 5 × Fin 5 × Fin 5)) : Plane := fun a b c => comb 1 0 a b c L I

lemma comb_pl (n : ℕ) (L I) (a b c : Row) : comb (1:ℝ) n a b c L I = pl L I a b c := by
  unfold pl
  induction L generalizing I with
  | nil => simp [comb]
  | cons v L ih => cases I with
    | nil => simp [comb]
    | cons i I => simp only [comb,ih I,pw_real,one_pow]
lemma pl_smul (L I) (s t u : ℝ) (a b c : Row) :
    pl L I (fun j => s*a j) (fun j => t*b j) (fun j => u*c j) = s*t*u*pl L I a b c := by
  unfold pl
  induction L generalizing I with
  | nil => simp [comb,cst]
  | cons v L ih => cases I with
    | nil => simp [comb,cst]
    | cons i I => simp only [comb,ih I,sym3]; ring
lemma pl_swap (L I) (a b c : Row) : pl L I a b c = pl L I b a c := by
  unfold pl
  induction L generalizing I with
  | nil => simp [comb]
  | cons v L ih => cases I with
    | nil => simp [comb]
    | cons i I => simp only [comb,ih I,sym3]; ring
lemma pl_cycle (L I) (a b c : Row) : pl L I a b c = pl L I b c a := by
  unfold pl
  induction L generalizing I with
  | nil => simp [comb]
  | cons v L ih => cases I with
    | nil => simp [comb]
    | cons i I => simp only [comb,ih I,sym3]; ring
lemma pick (i : Fin 5) (s : ℝ) (a : Row) : a i*s = ∑ j, (if j = i then s else 0)*a j := by
  simp [mul_comm]
lemma pl_straight (L I) : straight (pl L I) := by
  intro b c
  unfold pl
  induction L generalizing I with
  | nil => exact ⟨0,fun a => by simp [comb,cst]⟩
  | cons v L ih => cases I with
    | nil => exact ⟨0,fun a => by simp [comb,cst]⟩
    | cons i I =>
      obtain ⟨u,hu⟩ := ih I
      let s1 := v*(cst 1 5*(b i.2.1*c i.2.2+b i.2.2*c i.2.1))
      let s2 := v*(cst 1 5*(b i.1*c i.2.2+b i.2.2*c i.1))
      let s3 := v*(cst 1 5*(b i.1*c i.2.1+b i.2.1*c i.1))
      refine ⟨fun j => (if j = i.1 then s1 else 0)+(if j = i.2.1 then s2 else 0)+
        (if j = i.2.2 then s3 else 0)+u j,fun a => ?_⟩
      simp only [comb,hu a,add_mul,Finset.sum_add_distrib,← pick,pw_real,one_pow,sym3,s1,s2,s3]
      ring
lemma straight_comb {F G : Plane} (s t : ℝ) (hf : straight F) (hg : straight G) :
    straight (fun a b c => s*F a b c+t*G a b c) := by
  intro b c
  obtain ⟨u,hu⟩ := hf b c
  obtain ⟨v,hv⟩ := hg b c
  refine ⟨fun j => s*u j+t*v j,fun a => ?_⟩
  simp only [hu a,hv a,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

/-! ### Real forms of the pieces -/
lemma endY_scale (m s) (e q : ℝ) : endY m s e (e*q) = e*endY m s 1 q := by
  unfold endY; split <;> split <;> ring
lemma pin_row {a : Row} (h : pin a) :
    a = pinrow 1 (a 1) false ∨ (a 1 = 1 ∧ a = pinrow 1 (a 1) true) := by
  obtain ⟨_,_,h2,h0,h3,h4⟩ := h
  rcases h2 with h2|⟨h1,h2⟩
  · left; funext j; fin_cases j
    · simpa [pinrow,one,cst] using h0
    · simp [pinrow]
    · simpa [pinrow,cst] using h2
    · simpa [pinrow] using h3
    · simpa [pinrow,h3] using h4
  · refine Or.inr ⟨h1,?_⟩; funext j; fin_cases j
    · simpa [pinrow,one,cst] using h0
    · simp [pinrow]
    · simpa [pinrow,one,cst] using h2
    · simpa [pinrow] using h3
    · simpa [pinrow,h3] using h4

lemma ord_real (m s p va vb vc) (x q Z t a b c : ℝ) (hx : 0 ≤ x) (kp : 0 < ClockEcho.dg q)
    (hZ : Z*ClockEcho.dg q = 21/50*(1-q)) (hq : timeH m x = (1+x)*q)
    (h : 0 ≤ ordL m s p va vb vc x 1 t a b c) :
    (1+x)*formF p 1 (endY m s 1 q) (mult m s x/(1+x)) 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*c) +
      77/1000000000000*(1+x) ≤
    pl (list0 m s x) I0 (pinrow 1 a va) (pinrow 1 b vb) (pinrow 1 c vc) +
      t*pl (list1 m s x) I1 (pinrow 1 a va) (pinrow 1 b vb) (pinrow 1 c vc) := by
  have ep : 0 < 1+x := by linarith
  set k := (1+x)^2*ClockEcho.dg q with hk
  have kq : 0 < k := by positivity
  have o1 : (one:ℝ) = 1 := by simp [one,cst]
  have g : mult m s x = (1+x)*(mult m s x/(1+x)) := by field_simp
  have k1 : cst 21 49*((1+x)*(1+x)) + cst 59 499*((1+x)*q*(1+x)) + cst 461 999*((1+x)*q*((1+x)*q)) = k := by
    rw [hk]; simp only [cst,ClockEcho.dg]; push_cast; ring
  have z1 (u : ℝ) : k*1-cst 21 49*((1+x)*(1+x-(1+x)*q))*u = k*(1-Z*u) := by
    rw [hk]; simp only [cst]; push_cast
    linear_combination ((1+x)^2*u)*hZ
  unfold ordL ordF at h
  simp only [o1,hq,k1,comb_pl,pw_real,one_pow,mul_one,one_mul] at h
  have z2 (u : ℝ) : k-cst 21 49*((1+x)*(1+x-(1+x)*q))*u = k*(1-Z*u) := by rw [← z1 u,mul_one]
  rw [z2,z2,z2,z2,endY_scale,g] at h
  have fs := form_scale p (1+x) (endY m s 1 q) (mult m s x/(1+x)) k 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*c)
  rw [mul_one] at fs
  rw [fs] at h
  have c1 : (cst 77 999999999999:ℝ) = 77/1000000000000 := by simp only [cst]; norm_num
  rw [c1] at h
  have k4 : 0 < k^4 := by positivity
  refine le_of_mul_le_mul_left ?_ k4
  linarith only [h]

/-- The position of the common time among sorted atoms. -/
def spot (p : ℕ) (t a b c : ℝ) : Prop :=
  (p=0 ∧ t ≤ a) ∨ (p=1 ∧ a ≤ t ∧ t ≤ b) ∨ (p=2 ∧ b ≤ t ∧ t ≤ c) ∨ (p=3 ∧ c ≤ t)

lemma ord_all (m s) (h : ordOK m s = true) (x t a b c : ℝ) (hx : 0 ≤ x) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (a0 : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (c1 : c ≤ 1) (j : ℕ)
    (hj : j = 0 ∨ (j = 1 ∧ c = 1) ∨ (j = 2 ∧ b = 1) ∨ (j = 3 ∧ a = 1)) :
    ∃ p, spot p t a b c ∧
      0 ≤ ordL m s p (decide (3 ≤ j)) (decide (2 ≤ j)) (decide (1 ≤ j)) x 1 t a b c := by
  have R (u v : ℝ) : u+(v-u) = v := by ring
  rcases hj with rfl|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩
  · rcases le_total t a with ta|ta
    · refine ⟨0,Or.inl ⟨rfl,ta⟩,?_⟩
      have g := ordP_nonneg m s h 0 0 (by simp) t (a-t) (b-a) (c-b) (1-c) x t0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [ordP,R] at g; exact g
    rcases le_total t b with tb|tb
    · refine ⟨1,Or.inr (Or.inl ⟨rfl,ta,tb⟩),?_⟩
      have g := ordP_nonneg m s h 0 1 (by simp) a (t-a) (b-t) (c-b) (1-c) x a0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [ordP,R] at g; exact g
    rcases le_total t c with tc|tc
    · refine ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,tb,tc⟩)),?_⟩
      have g := ordP_nonneg m s h 0 2 (by simp) a (b-a) (t-b) (c-t) (1-c) x a0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [ordP,R] at g; exact g
    · refine ⟨3,Or.inr (Or.inr (Or.inr ⟨rfl,tc⟩)),?_⟩
      have g := ordP_nonneg m s h 0 3 (by simp) a (b-a) (c-b) (t-c) (1-t) x a0 (by linarith)
        (by linarith) (by linarith) (by linarith) hx
      simp only [ordP,R] at g; exact g
  · subst e
    rcases le_total t a with ta|ta
    · refine ⟨0,Or.inl ⟨rfl,ta⟩,?_⟩
      have g := ordP_nonneg m s h 1 0 (by simp) t (a-t) (b-a) (1-b) 0 x t0 (by linarith)
        (by linarith) (by linarith) le_rfl hx
      simp only [ordP,R] at g; exact g
    rcases le_total t b with tb|tb
    · refine ⟨1,Or.inr (Or.inl ⟨rfl,ta,tb⟩),?_⟩
      have g := ordP_nonneg m s h 1 1 (by simp) a (t-a) (b-t) (1-b) 0 x a0 (by linarith)
        (by linarith) (by linarith) le_rfl hx
      simp only [ordP,R] at g; exact g
    · refine ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,tb,t1⟩)),?_⟩
      have g := ordP_nonneg m s h 1 2 (by simp) a (b-a) (t-b) (1-t) 0 x a0 (by linarith)
        (by linarith) (by linarith) le_rfl hx
      simp only [ordP,R] at g; exact g
  · subst e
    obtain rfl : c = 1 := le_antisymm c1 bc
    rcases le_total t a with ta|ta
    · refine ⟨0,Or.inl ⟨rfl,ta⟩,?_⟩
      have g := ordP_nonneg m s h 2 0 (by simp) t (a-t) (1-a) 0 0 x t0 (by linarith)
        (by linarith) le_rfl le_rfl hx
      simp only [ordP,R] at g; exact g
    · refine ⟨1,Or.inr (Or.inl ⟨rfl,ta,t1⟩),?_⟩
      have g := ordP_nonneg m s h 2 1 (by simp) a (t-a) (1-t) 0 0 x a0 (by linarith)
        (by linarith) le_rfl le_rfl hx
      simp only [ordP,R] at g; exact g
  · subst e
    obtain rfl : b = 1 := le_antisymm (bc.trans c1) ab
    obtain rfl : c = 1 := le_antisymm c1 bc
    refine ⟨0,Or.inl ⟨rfl,t1⟩,?_⟩
    have g := ordP_nonneg m s h 3 0 (by simp) t (1-t) 0 0 0 x t0 (by linarith)
      le_rfl le_rfl le_rfl hx
    simp only [ordP,R] at g; exact g

lemma form_mix (p : ℕ) (c d Y0 Y1 g0 g1 h T A D E : ℝ) (cd : c+d = 1) :
    formF p 1 (c*Y0+d*Y1) (c*g0+d*g1) h T A D E =
      c*formF p 1 Y0 g0 h T A D E+d*formF p 1 Y1 g1 h T A D E := by
  obtain rfl : c = 1-d := by linarith
  unfold formF; split <;> ring

/-- Averages of the two ends of the common interval. -/
def F0 (m : ℕ) (x c d : ℝ) : Plane := fun u v w =>
  c*pl (list0 m false x) I0 u v w+d*pl (list0 m true x) I0 u v w
def F1 (m : ℕ) (x c d : ℝ) : Plane := fun u v w =>
  c*pl (list1 m false x) I1 u v w+d*pl (list1 m true x) I1 u v w
def yy (m : ℕ) (q c d : ℝ) := c*endY m false 1 q+d*endY m true 1 q
def gg (m : ℕ) (x c d : ℝ) := (c*mult m false x+d*mult m true x)/(1+x)

lemma F0_swap (m x c d) (u v w : Row) : F0 m x c d u v w = F0 m x c d v u w := by
  simp only [F0]; rw [pl_swap _ _ u v w,pl_swap _ _ u v w]
lemma F1_swap (m x c d) (u v w : Row) : F1 m x c d u v w = F1 m x c d v u w := by
  simp only [F1]; rw [pl_swap _ _ u v w,pl_swap _ _ u v w]
lemma F0_cycle (m x c d) (u v w : Row) : F0 m x c d u v w = F0 m x c d v w u := by
  simp only [F0]; rw [pl_cycle _ _ u v w,pl_cycle _ _ u v w]
lemma F1_cycle (m x c d) (u v w : Row) : F1 m x c d u v w = F1 m x c d v w u := by
  simp only [F1]; rw [pl_cycle _ _ u v w,pl_cycle _ _ u v w]

/-- The ordered inequality for rows in sorted live patterns. -/
lemma ord_mix (m) (h0 : ordOK m false = true) (h1 : ordOK m true = true) (x q Z c d : ℝ) (hx : 0 ≤ x)
    (kp : 0 < ClockEcho.dg q) (zp : 0 < Z) (hZ : Z*ClockEcho.dg q = 21/50*(1-q))
    (hq : timeH m x = (1+x)*q) (hc : 0 ≤ c) (hd : 0 ≤ d) (cd : c+d = 1) (yp : 0 < yy m q c d)
    (t a b e : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a0 : 0 ≤ a) (ab : a ≤ b) (be : b ≤ e) (e1 : e ≤ 1) (j : ℕ)
    (hj : j = 0 ∨ (j = 1 ∧ e = 1) ∨ (j = 2 ∧ b = 1) ∨ (j = 3 ∧ a = 1)) :
    let A := pinrow 1 a (decide (3 ≤ j))
    let B := pinrow 1 b (decide (2 ≤ j))
    let C := pinrow 1 e (decide (1 ≤ j))
    (1+x)*(yy m q c d*kernel (yy m q c d) (gg m x c d/yy m q c d) (Z*t) (Z*a) (Z*b) (Z*e) Z+
      77/1000000000000) ≤ F0 m x c d A B C+t*F1 m x c d A B C := by
  intro A B C
  obtain ⟨p,hp,g0⟩ := ord_all m false h0 x t a b e hx t0 t1 a0 ab be e1 j hj
  obtain ⟨p',hp',g1⟩ := ord_all m true h1 x t a b e hx t0 t1 a0 ab be e1 j hj
  have r0 := ord_real m false p _ _ _ x q Z t a b e hx kp hZ hq g0
  have r1 := ord_real m true p' _ _ _ x q Z t a b e hx kp hZ hq g1
  have ker (p) (hp : spot p t a b e) (Y γ : ℝ) (yp : 0 < Y) := form_kernel p Y γ (Z*t) (Z*a) (Z*b) (Z*e) Z yp
    (mul_le_mul_of_nonneg_left ab zp.le) (mul_le_mul_of_nonneg_left be zp.le)
    (by nlinarith) (by
      rcases hp with ⟨e,h⟩|⟨e,h,h'⟩|⟨e,h,h'⟩|⟨e,h⟩
      · exact Or.inl ⟨e,mul_le_mul_of_nonneg_left h zp.le⟩
      · exact Or.inr (Or.inl ⟨e,mul_le_mul_of_nonneg_left h zp.le,mul_le_mul_of_nonneg_left h' zp.le⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e,mul_le_mul_of_nonneg_left h zp.le,mul_le_mul_of_nonneg_left h' zp.le⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e,mul_le_mul_of_nonneg_left h zp.le⟩)))
  have end_pos (s) : 0 < endY m s 1 q ∨ True := Or.inr trivial
  -- both positions give the same value of the kernel form
  have same (Y γ : ℝ) (yp : 0 < Y) := (ker p hp Y γ yp).symm.trans (ker p' hp' Y γ yp)
  have base (Y g : ℝ) (yp : 0 < Y) : formF p 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) =
      formF p' 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) := by
    have := same Y (g/Y) yp
    rwa [mul_div_cancel₀ _ yp.ne'] at this
  have lin (p : ℕ) (Y g : ℝ) : formF p 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) =
      2*formF p 1 ((Y+1)/2) (g/2) 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) -
        formF p 1 1 0 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) := by
    unfold formF; split <;> ring
  have ey : 0 < endY m true 1 q ∨ endY m true 1 q ≤ 0 := lt_or_ge _ _
  have swap (Y g : ℝ) : formF p 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) =
      formF p' 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) := by
    have u := base (|Y|+1) g (by positivity)
    have v := base (|Y|+2) g (by positivity)
    have w (p : ℕ) : formF p 1 Y g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) =
        (|Y|+2-Y)*formF p 1 (|Y|+1) g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) -
        (|Y|+1-Y)*formF p 1 (|Y|+2) g 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) := by
      unfold formF; split <;> ring
    rw [w p,w p',u,v]
  rw [← swap] at r1
  rw [ker p hp _ _ yp,mul_div_cancel₀ _ yp.ne']
  have mx := form_mix p c d (endY m false 1 q) (endY m true 1 q) (mult m false x/(1+x))
    (mult m true x/(1+x)) 1 (1-Z*t) (1-Z*a) (1-Z*b) (1-Z*e) cd
  have ge : gg m x c d = c*(mult m false x/(1+x))+d*(mult m true x/(1+x)) := by unfold gg; ring
  rw [ge]; unfold yy; rw [mx]
  have q0 := mul_le_mul_of_nonneg_left r0 hc
  have q1 := mul_le_mul_of_nonneg_left r1 hd
  have s := add_le_add q0 q1
  have eps : c*(77/1000000000000*(1+x))+d*(77/1000000000000*(1+x)) = 77/1000000000000*(1+x) := by
    rw [← add_mul,cd,one_mul]
  simp only [F0,F1]
  refine le_trans (le_of_eq ?_) (s.trans (le_of_eq ?_))
  · linear_combination -eps
  · ring
end
end LateSign

namespace LateSign
open ClockFive ClockExit
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

lemma real_KF (W w : ℝ) (_ : W ≠ 0) : KF W (W*w) = W^4*ClockEcho.K w := by
  simp only [KF,slowF,capF,ClockEcho.K,ClockEcho.cap,ClockQuad.H,cst]; push_cast; ring
lemma real_JF (W w : ℝ) (_ : W ≠ 0) : JF W (W*w) = W^4*ClockEcho.J w := by
  simp only [JF,slowF,capF,ClockEcho.J,ClockEcho.cap,ClockQuad.H,cst,pw_real]; push_cast; ring
lemma real_cap (W w : ℝ) : capF W (W*w) = W^2*ClockEcho.cap w := by
  simp only [capF,ClockEcho.cap,ClockQuad.H,cst]; push_cast; ring
lemma real_cut (br) : cutF br = ClockEcho.cut br := by
  cases br <;> simp only [cutF,roomC,ClockEcho.cut,ClockEcho.room,ClockQuad.β,cst] <;> norm_num
lemma real_del (br) : delF br = ClockEcho.delta br := by
  cases br <;> simp only [delF,roomC,ClockEcho.delta,ClockEcho.room,ClockQuad.β,cst] <;> norm_num
lemma real_gap (br) (W w : ℝ) : gapF br W (W*w) = W*(ClockQuad.β-ClockEcho.cut br-w) := by
  simp only [gapF,real_cut,ClockQuad.β,cst]; push_cast; ring

/-- The score with one survival profile. -/
def sc (br : Bool) (Y x y z : ℝ) := Y*(x*y*z)-ClockEcho.delta br-21/1000000000-loss Y x y z

lemma real_score (br) (e Y x y z : ℝ) : scoreF br e (e*Y) (e*x) (e*y) (e*z) = e^7*sc br Y x y z := by
  simp only [scoreF,meanF,sqF,tailF,real_del,sc,loss,ClockMean.R,ClockQuad.tail,ClockMean.strength,
    ClockMean.L,ClockQuad.H,pw_real,cst]
  push_cast
  ring

lemma score_symm (br) (Y x y z : ℝ) : sc br Y x y z - Y*(x*y*z) = -loss x Y y z - ClockEcho.delta br-21/1000000000 := by
  simp only [sc,loss,ClockMean.R,ClockQuad.tail,ClockMean.strength]; ring

lemma score_chord (br) (Y0 Y1 c d x y z : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (cd : c+d = 1)
    (h0 : ClockMean.L ≤ Y0) (h0' : Y0 ≤ 1) (h1 : ClockMean.L ≤ Y1) (h1' : Y1 ≤ 1)
    (hx : ClockMean.L ≤ x) (hx' : x ≤ 1) (hy : ClockMean.L ≤ y) (hy' : y ≤ 1)
    (hz : ClockMean.L ≤ z) (hz' : z ≤ 1) :
    c*sc br Y0 x y z+d*sc br Y1 x y z ≤ sc br (c*Y0+d*Y1) x y z := by
  have m0 : ClockMean.L ≤ c*Y0+d*Y1 := by
    have := add_le_add (mul_le_mul_of_nonneg_left h0 hc) (mul_le_mul_of_nonneg_left h1 hd)
    rwa [← add_mul,cd,one_mul] at this
  have m1 : c*Y0+d*Y1 ≤ 1 := by
    have := add_le_add (mul_le_mul_of_nonneg_left h0' hc) (mul_le_mul_of_nonneg_left h1' hd)
    rwa [← add_mul,cd,one_mul] at this
  obtain ⟨l,hl⟩ := loss_line (x:=c*Y0+d*Y1) (Y:=x) (y:=y) (z:=z) m0 m1 hy hy' hz hz' hx hx'
  have u := mul_le_mul_of_nonneg_left (hl Y0 h0 h0') hc
  have v := mul_le_mul_of_nonneg_left (hl Y1 h1 h1') hd
  have s (Y) := score_symm br Y x y z
  have e : c*((Y0-(c*Y0+d*Y1))*l)+d*((Y1-(c*Y0+d*Y1))*l) = 0 := by
    obtain rfl : c = 1-d := by linarith
    ring
  have k : c*loss x (c*Y0+d*Y1) y z+d*loss x (c*Y0+d*Y1) y z = loss x (c*Y0+d*Y1) y z := by
    rw [← add_mul,cd,one_mul]
  have w1 := s Y0
  have w2 := s Y1
  have w3 := s (c*Y0+d*Y1)
  have cc : c*(ClockEcho.delta br+21/1000000000)+d*(ClockEcho.delta br+21/1000000000) =
      ClockEcho.delta br+21/1000000000 := by rw [← add_mul,cd,one_mul]
  have p1 : c*sc br Y0 x y z = c*(Y0*(x*y*z))-c*loss x Y0 y z-c*(ClockEcho.delta br+21/1000000000) := by
    linear_combination c*w1
  have p2 : d*sc br Y1 x y z = d*(Y1*(x*y*z))-d*loss x Y1 y z-d*(ClockEcho.delta br+21/1000000000) := by
    linear_combination d*w2
  have p3 : sc br (c*Y0+d*Y1) x y z = (c*Y0+d*Y1)*(x*y*z)-loss x (c*Y0+d*Y1) y z-
      (ClockEcho.delta br+21/1000000000) := by linear_combination w3
  rw [p1,p2,p3]
  linarith only [u,v,e,k,cc]

lemma surv_scale (e q : ℝ) (i : Fin 5) : surv e (e*q) i = e*surv 1 q i := by
  match i with
  | 0 => change e = e*1; ring
  | 1 => change cst 29 49*e+cst 21 49*(e*q) = e*(cst 29 49*1+cst 21 49*q); ring
  | 2 => change cst 29 49*e = e*(cst 29 49*1); ring
  | 3 => change cst 29 49*e = e*(cst 29 49*1); ring
  | 4 => change cst 29 49*e = e*(cst 29 49*1); ring
lemma dgF_real (e q : ℝ) : dgF e (e*q) = e^2*ClockEcho.dg q := by
  simp only [dgF,ClockEcho.dg,cst]; push_cast; ring
lemma idle_scale (e k : ℝ) (i : Fin 5) : idleF e (e^2*k) i = e^2*idleF 1 k i := by
  match i with
  | 0 => change e*e = e^2*(1*1); ring
  | 1 => change e*e-e^2*k = e^2*(1*1-k); ring
  | 2 => change cst 29 49*(e*e) = e^2*(cst 29 49*(1*1)); ring
  | 3 => change cst 29 49*(e*e) = e^2*(cst 29 49*(1*1)); ring
  | 4 => change cst 29 49*(e*e) = e^2*(cst 29 49*(1*1)); ring

section point
variable {q : ℝ} (ql : 0 < q) (qh : q < 1)
include ql qh
lemma scale_k : (1-q)*scale q = ClockEcho.dg q := by
  obtain ⟨dp,z,_,_,e,_⟩ := ClockFive.limits ql qh
  unfold scale
  field_simp
  linarith
lemma elapsed_scale : ClockEcho.elapsed q*scale q = 21/50 := by
  obtain ⟨dp,z,_,_,e,_⟩ := ClockFive.limits ql qh
  unfold scale; field_simp
lemma X_point (i : Fin 5) : X q (point q i) = surv 1 q i := by
  obtain ⟨dp,z,_,_,e,_⟩ := ClockFive.limits ql qh
  have s := elapsed_scale ql qh
  fin_cases i <;> simp [X,point,obs,surv,cst] <;> linarith
lemma B_point (i : Fin 5) : ClockFive.B q (point q i) = idleF 1 (ClockEcho.dg q) i := by
  obtain ⟨dp,z,_,_,e,_⟩ := ClockFive.limits ql qh
  have s := elapsed_scale ql qh
  fin_cases i <;> simp [ClockFive.B,X,point,obs,idleF,cst] <;> linarith
lemma row_point (e : ℝ) (i : Fin 5) : rowF e (e^2*ClockEcho.dg q) (e*(1-q)) i =
    fun j => e^3*(1-q)*point q i j := by
  have s := scale_k ql qh
  funext j
  fin_cases i <;> fin_cases j <;> simp [rowF,point,obs,cst] <;>
    first | ring1 | linear_combination (-(e^3))*s
end point

lemma fee_point {q : ℝ} (ql : 0 < q) (qh : q < 1) (e : ℝ) (i j l : Fin 5) (A I) :
    feeF e (e^2*ClockEcho.dg q) (e*(1-q)) i j l A I =
      (e^3*(1-q))^3*pl A I (point q i) (point q j) (point q l) := by
  unfold feeF
  rw [row_point ql qh,row_point ql qh,row_point ql qh]
  have o1 : (one:ℝ) = 1 := by simp [one,cst]
  rw [o1,comb_pl,pl_smul]; ring

lemma joint_real (e x1 x2 x3 b1 b2 b3 : ℝ) :
    jointF e (e*x1) (e*x2) (e*x3) (e^2*b1) (e^2*b2) (e^2*b3) = e^6*ClockEcho.joint x1 x2 x3 b1 b2 b3 := by
  simp only [jointF,ClockEcho.joint,ClockEcho.cross,pw_real,cst]; push_cast; ring

/-- The budget times `Y` and the remaining fast mass, before the chord in `Y`; `v` is the readiness. -/
def br0 (K J U f w Y g S E T Q P v : ℝ) :=
  ((K*U+J*w)*Y-J*w*g)*S-f*K*Y*E-f*J*P+f*v*(28/25*(4/5*(T-Q)-4/25*E)-(4/5+13/10*w)*Q)

lemma core_real (full : Bool) (K J U f W w Y g S E T Q s R t e : ℝ) :
    coreF full (W^4*K) (W^4*J) (W^2*U) (W*f) W (W*w) (e*Y) (e*g) (e^7*S) (e^6*E) (e^6*T) (e^6*Q)
      (e^13*t^4*s) (e^2*R) 1 (pw (e*t) 4*e) e =
      W^6*e^13*t^4*br0 K J U f w Y g S E T Q s (if full then R else 0) := by
  cases full <;> simp only [coreF,br0,pw_real,cst,if_true,if_false,Bool.false_eq_true] <;>
    push_cast <;> ring

/-- Largest common readiness at a point of the common interval. -/
def roof' (m : ℕ) (q c d : ℝ) := (if high m then c else d)*(ClockEcho.dg q-21/50*(1-q))

lemma term_real (m) (h : termOK m = true) (full : Bool) (i j l) (hi : (i,j,l) ∈ triples) (n) (hn : n ∈ [0,1,2,3])
    (y c d x q w : ℝ) (hy : 0 ≤ y) (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (cd : c+d = 1)
    (ql : 0 < q) (qh : q < 1) (hq : timeH m x = (1+x)*q)
    (hw : cst (endW n).1 99+cst (endW n).2 99*y = (1+y)*w) :
    0 ≤ br0 (ClockEcho.K w) (ClockEcho.J w) (ClockEcho.cap w) (ClockQuad.β-ClockEcho.cut (branch m)-w) w
      (yy m q c d) (gg m x c d)
      (c*sc (branch m) (endY m false 1 q) (surv 1 q i) (surv 1 q j) (surv 1 q l)+
        d*sc (branch m) (endY m true 1 q) (surv 1 q i) (surv 1 q j) (surv 1 q l))
      (surv 1 q i*surv 1 q j*surv 1 q l-idleF 1 (ClockEcho.dg q) i*idleF 1 (ClockEcho.dg q) j*idleF 1 (ClockEcho.dg q) l)
      (ClockEcho.joint (surv 1 q i) (surv 1 q j) (surv 1 q l) (idleF 1 (ClockEcho.dg q) i)
        (idleF 1 (ClockEcho.dg q) j) (idleF 1 (ClockEcho.dg q) l))
      (idleF 1 (ClockEcho.dg q) i*idleF 1 (ClockEcho.dg q) j*idleF 1 (ClockEcho.dg q) l)
      ((F0 m x c d (point q i) (point q j) (point q l)+(1-yy m q c d)*(ClockEcho.dg q/(21/50*(1-q)))*
        F1 m x c d (point q i) (point q j) (point q l))/(1+x))
      (if full then roof' m q c d else 0) := by
  have ep : 0 < 1+x := by linarith
  have wp : 0 < 1+y := by linarith
  have tp : 0 < 1-q := by linarith
  have g := termL_nonneg m h full i j l hi n hn y c d x hy hc hd hx
  have o1 : (one:ℝ) = 1 := by simp [one,cst]
  have tt : 1+x-(1+x)*q = (1+x)*(1-q) := by ring
  have mm (s) : mult m s x = (1+x)*(mult m s x/(1+x)) := by field_simp
  have e1 : c*((1+x)*endY m false 1 q)+d*((1+x)*endY m true 1 q) = (1+x)*yy m q c d := by unfold yy; ring
  have e2 : c*mult m false x+d*mult m true x = (1+x)*gg m x c d := by unfold gg; field_simp
  unfold termL termF at g
  simp only [o1,hq,hw,tt,dgF_real,endY_scale,surv_scale,idle_scale,real_score,joint_real,real_KF _ _ wp.ne',
    real_JF _ _ wp.ne',real_cap,real_gap,fee_point ql qh,e1,e2,cd] at g
  have a1 (S0 S1 : ℝ) : c*((1+x)^7*S0)+d*((1+x)^7*S1) = (1+x)^7*(c*S0+d*S1) := by ring
  have a2 (a b c' u v w' : ℝ) : (1+x)*a*((1+x)*b)*((1+x)*c')*pw (1+x) 3-(1+x)^2*u*((1+x)^2*v)*((1+x)^2*w') =
      (1+x)^6*(a*b*c'-u*v*w') := by rw [pw_real]; ring
  have a3 (u v w' : ℝ) : (1+x)^2*u*((1+x)^2*v)*((1+x)^2*w') = (1+x)^6*(u*v*w') := by ring
  have a4 : (if high m then c else d)*((1+x)^2*ClockEcho.dg q-cst 21 49*((1+x)*((1+x)*(1-q))))*1 =
      (1+x)^2*roof' m q c d := by unfold roof'; simp only [cst]; push_cast; ring
  rw [a2,a3,a1,a4] at g
  have a5 (p0 p1 r0 r1 : ℝ) : (1+x)*(1-q)*((1+x)*(1+x))*(1*(c*(((1+x)^3*(1-q))^3*p0)+d*(((1+x)^3*(1-q))^3*p1)))+
      (c*(1+x-(1+x)*endY m false 1 q)+d*(1+x-(1+x)*endY m true 1 q))*(cst 50 20*((1+x)^2*ClockEcho.dg q))*
        (c*(((1+x)^3*(1-q))^3*r0)+d*(((1+x)^3*(1-q))^3*r1)) =
      (1+x)^13*(1-q)^4*(((c*p0+d*p1)+(1-yy m q c d)*(ClockEcho.dg q/(21/50*(1-q)))*(c*r0+d*r1))/(1+x)) := by
    have u : c*(1+x-(1+x)*endY m false 1 q)+d*(1+x-(1+x)*endY m true 1 q) = (1+x)*(1-yy m q c d) := by
      unfold yy; linear_combination (1+x)*cd
    rw [u]; simp only [cst]; push_cast; field_simp
  rw [a5,core_real] at g
  have pos : 0 < (1+y)^6*(1+x)^13*(1-q)^4 := by positivity
  exact nonneg_of_mul_nonneg_right g pos
end
end LateSign

namespace LateSign
open ClockFive ClockExit
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

lemma flipF {F : Plane} (hs : ∀ u v w, F u v w = F v u w) (hc : ∀ u v w, F u v w = F v w u)
    (u v w : Row) : F u v w = F w v u ∧ F u v w = F u w v := by
  constructor
  · rw [hc u v w,hs v w u]
  · rw [hc u v w,hc v w u,hs w u v]

lemma ord_rows (m) (h0 : ordOK m false = true) (h1 : ordOK m true = true) (x q Z c d : ℝ) (hx : 0 ≤ x)
    (kp : 0 < ClockEcho.dg q) (zp : 0 < Z) (hZ : Z*ClockEcho.dg q = 21/50*(1-q))
    (hq : timeH m x = (1+x)*q) (hc : 0 ≤ c) (hd : 0 ≤ d) (cd : c+d = 1) (yp : 0 < yy m q c d)
    (t : ℝ) (A B C : Row) (t0 : 0 ≤ t) (t1 : t ≤ 1) (ha : pin A) (hb : pin B) (he : pin C)
    (ab : A 1 ≤ B 1) (be : B 1 ≤ C 1) :
    (1+x)*(yy m q c d*kernel (yy m q c d) (gg m x c d/yy m q c d) (Z*t) (Z*A 1) (Z*B 1) (Z*C 1) Z+
      77/1000000000000) ≤ F0 m x c d A B C+t*F1 m x c d A B C := by
  have M := ord_mix m h0 h1 x q Z c d hx kp zp hZ hq hc hd cd yp t
  have a0 := ha.1
  have c1 := he.2.1
  have b1 := hb.2.1
  have s0 := F0_swap m x c d
  have s1 := F1_swap m x c d
  have y0 := F0_cycle m x c d
  have y1 := F1_cycle m x c d
  obtain ⟨a,aa⟩ : ∃ a, a = A 1 := ⟨_,rfl⟩
  obtain ⟨b,bb⟩ : ∃ b, b = B 1 := ⟨_,rfl⟩
  obtain ⟨e,ee⟩ : ∃ e, e = C 1 := ⟨_,rfl⟩
  rw [← aa,← bb] at ab
  rw [← bb,← ee] at be
  rw [← aa] at a0
  rw [← bb] at b1
  rw [← ee] at c1
  rcases pin_row ha with ra|⟨va,ra⟩ <;> rcases pin_row hb with rb|⟨vb,rb⟩ <;>
    rcases pin_row he with rc|⟨vc,rc⟩ <;> rw [← aa,← bb,← ee,ra,rb,rc,← aa,← bb,← ee]
  · exact M a b e t0 t1 a0 ab be c1 0 (Or.inl rfl)
  · exact M a b e t0 t1 a0 ab be c1 1 (Or.inr (Or.inl ⟨rfl,ee.trans vc⟩))
  · have hb1 : b = 1 := bb.trans vb
    have he1 : e = 1 := le_antisymm c1 (hb1 ▸ be)
    rw [(flipF s0 y0 _ _ _).2,(flipF s1 y1 _ _ _).2]
    have r := M a b e t0 t1 a0 ab be c1 1 (Or.inr (Or.inl ⟨rfl,he1⟩))
    rw [he1,hb1] at r ⊢; exact r
  · exact M a b e t0 t1 a0 ab be c1 2 (Or.inr (Or.inr (Or.inl ⟨rfl,bb.trans vb⟩)))
  · have ha1 : a = 1 := aa.trans va
    have hb1 : b = 1 := le_antisymm b1 (ha1 ▸ ab)
    have he1 : e = 1 := le_antisymm c1 (hb1 ▸ be)
    rw [(flipF s0 y0 _ _ _).1,(flipF s1 y1 _ _ _).1]
    have r := M a b e t0 t1 a0 ab be c1 1 (Or.inr (Or.inl ⟨rfl,he1⟩))
    rw [he1,hb1,ha1] at r ⊢; exact r
  · have ha1 : a = 1 := aa.trans va
    have hb1 : b = 1 := le_antisymm b1 (ha1 ▸ ab)
    rw [s0,s1]
    have r := M a b e t0 t1 a0 ab be c1 2 (Or.inr (Or.inr (Or.inl ⟨rfl,hb1⟩)))
    rw [hb1,ha1] at r ⊢; exact r
  · have ha1 : a = 1 := aa.trans va
    have hb1 : b = 1 := bb.trans vb
    have he1 : e = 1 := le_antisymm c1 (hb1 ▸ be)
    rw [(flipF s0 y0 _ _ _).1,(flipF s1 y1 _ _ _).1]
    have r := M a b e t0 t1 a0 ab be c1 2 (Or.inr (Or.inr (Or.inl ⟨rfl,hb1⟩)))
    rw [he1,hb1,ha1] at r ⊢; exact r
  · exact M a b e t0 t1 a0 ab be c1 3 (Or.inr (Or.inr (Or.inr ⟨rfl,aa.trans va⟩)))

lemma mult_bound (m : ℕ) (hm : m < 8) (s : Bool) (x q : ℝ) (hx : 0 ≤ x) (hq : timeH m x = (1+x)*q) :
    0 ≤ mult m s x ∧ mult m s x ≤ (1+x)*endY m s 1 q := by
  interval_cases m <;> cases s <;>
    simp only [mult,book,cst,endY,high,timeH,lohi,if_true,if_false,Bool.false_eq_true] at hq ⊢ <;>
    push_cast at hq ⊢ <;> constructor <;> linarith

lemma mass_pick (w : ℝ) (l : 6/25 ≤ w) (u : w ≤ 21/50) :
    ∃ n ∈ [0,1,2,3], ∃ y : ℝ, 0 ≤ y ∧ cst (endW n).1 99+cst (endW n).2 99*y = (1+y)*w := by
  have go (a b : ℝ) (h : a ≤ w) (h' : w < b) : 0 ≤ (w-a)/(b-w) ∧
      a+b*((w-a)/(b-w)) = (1+(w-a)/(b-w))*w := by
    have p : 0 < b-w := by linarith
    exact ⟨div_nonneg (by linarith) p.le,by field_simp; ring⟩
  rcases lt_or_ge w (3/10) with h|h
  · obtain ⟨p,e⟩ := go (6/25) (3/10) l h
    exact ⟨0,by simp,_,p,by simp only [endW,cst]; norm_num; linarith⟩
  rcases lt_or_ge w (9/25) with h'|h'
  · obtain ⟨p,e⟩ := go (3/10) (9/25) h h'
    exact ⟨1,by simp,_,p,by simp only [endW,cst]; norm_num; linarith⟩
  rcases lt_or_ge w (21/50) with g|g
  · obtain ⟨p,e⟩ := go (9/25) (21/50) h' g
    exact ⟨2,by simp,_,p,by simp only [endW,cst]; norm_num; linarith⟩
  · exact ⟨3,by simp,0,le_rfl,by simp only [endW,cst]; norm_num; linarith⟩

lemma signs_w (w : ℝ) (l : 6/25 ≤ w) (u : w ≤ 21/50) :
    0 ≤ ClockEcho.K w ∧ 0 ≤ ClockEcho.J w ∧ 0 ≤ ClockEcho.cap w := by
  have c : 0 ≤ ClockEcho.cap w := by
    unfold ClockEcho.cap ClockQuad.H
    apply mul_nonneg <;> linarith
  have y : 2/5 ≤ 1-w-ClockEcho.cap w := by
    unfold ClockEcho.cap ClockQuad.H
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
  have x : 29/50 ≤ 1-w := by linarith
  refine ⟨?_,?_,c⟩
  · unfold ClockEcho.K; dsimp only
    have : 0 ≤ 1-w-ClockEcho.cap w := by linarith
    have : 0 ≤ 1-w := by linarith
    positivity
  · unfold ClockEcho.J; dsimp only
    nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr y),mul_self_nonneg (1-w-29/50),
      mul_self_nonneg (1-w-ClockEcho.cap w-2/5)]

lemma gap_pos (br : Bool) (w : ℝ) (u : w ≤ 21/50) : 0 < ClockQuad.β-ClockEcho.cut br-w := by
  have : ClockEcho.cut br ≤ 1/15 := by
    cases br <;> simp only [ClockEcho.cut,ClockEcho.room,ClockQuad.β] <;> norm_num
  unfold ClockQuad.β
  linarith

lemma surv_band {q : ℝ} (ql : 0 < q) (qh : q < 1) (i : Fin 5) :
    ClockMean.L ≤ surv 1 q i ∧ surv 1 q i ≤ 1 := by
  rw [← X_point ql qh i]; exact point_band ql qh i

lemma sorted_mem : ∀ i j l : Fin 5, i ≤ j → j ≤ l → (i,j,l) ∈ triples := by decide

lemma budget_swap {F : Plane} (hs : ∀ u v w, F u v w = F v u w) (q Y w r g d : ℝ) (a b c : Row) :
    budget q Y w r g d F a b c = budget q Y w r g d F b a c := by
  unfold budget charge loss ClockEcho.joint ClockEcho.cross
  rw [hs a b c]; dsimp only; ring

lemma sort3 {T : Fin 5 → Fin 5 → Fin 5 → Prop} (hs : ∀ i j l, T i j l → T j i l)
    (hc : ∀ i j l, T i j l → T j l i) (h : ∀ i j l, i ≤ j → j ≤ l → T i j l) (i j l) : T i j l := by
  rcases le_total i j with a|a <;> rcases le_total j l with b|b <;> rcases le_total i l with c|c
  · exact h _ _ _ a b
  · exact h _ _ _ a b
  · exact hc _ _ _ (hs _ _ _ (h i l j c b))
  · exact hc _ _ _ (h l i j c a)
  · exact hs _ _ _ (h j i l a c)
  · exact hc _ _ _ (hc _ _ _ (h j l i b c))
  · exact hc _ _ _ (hc _ _ _ (hs _ _ _ (h l j i b a)))
  · exact hc _ _ _ (hc _ _ _ (hs _ _ _ (h l j i b a)))

theorem make_rule (m : ℕ) (hm : m < 8) (h0 : ordOK m false = true) (h1 : ordOK m true = true)
    (ht : termOK m = true) (x q w u c d : ℝ) (hx : 0 ≤ x) (ql : 0 < q) (qh : q < 1)
    (hq : timeH m x = (1+x)*q) (hc : 0 ≤ c) (hd : 0 ≤ d) (cd : c+d = 1)
    (yl : 29/50 ≤ yy m q c d) (yu : yy m q c d ≤ 1)
    (e0 : ClockMean.L ≤ endY m false 1 q ∧ endY m false 1 q ≤ 1)
    (e1 : ClockMean.L ≤ endY m true 1 q ∧ endY m true 1 q ≤ 1)
    (wl : 6/25 ≤ w) (wu : w ≤ 21/50) (u0 : 0 ≤ u) (ur : u ≤ roof' m q c d) :
    Nonempty (Rule q (yy m q c d) w (u/yy m q c d) (branch m)) := by
  obtain ⟨kp,zp,zu,sp,eq1,eq2⟩ := ClockFive.limits ql qh
  obtain ⟨Kp,Jp,Up⟩ := signs_w w wl wu
  have fp := gap_pos (branch m) w wu
  obtain ⟨n,hn,y,hy,hw⟩ := mass_pick w wl wu
  have ep : 0 < 1+x := by linarith
  have tp : 0 < 1-q := by linarith
  have M0 := mult_bound m hm false x q hx hq
  have M1 := mult_bound m hm true x q hx hq
  have g0 : 0 ≤ gg m x c d := by
    have := M0.1; have := M1.1; unfold gg; positivity
  have g1 : gg m x c d ≤ yy m q c d := by
    unfold gg; rw [div_le_iff₀ ep]
    have a := mul_le_mul_of_nonneg_left M0.2 hc
    have b := mul_le_mul_of_nonneg_left M1.2 hd
    refine (add_le_add a b).trans (le_of_eq ?_)
    unfold yy; ring
  set Y := yy m q c d with hY
  set Z := ClockEcho.elapsed q with hZdef
  have yp : 0 < Y := by linarith
  let P : Plane := fun a b l => 1/((1+x)*Y)*F1 m x c d a b l+0*F1 m x c d a b l
  let G : Plane := fun a b l => 1/((1+x)*Y)*F0 m x c d a b l+(1-Y)/Z/((1+x)*Y)*F1 m x c d a b l
  have s0 : straight (F0 m x c d) := straight_comb c d (pl_straight _ _) (pl_straight _ _)
  have s1 : straight (F1 m x c d) := straight_comb c d (pl_straight _ _) (pl_straight _ _)
  have swG : ∀ a b l, G a b l = G b a l := fun a b l => by
    simp only [G]; rw [F0_swap,F1_swap]
  have cyG : cycles G := fun a b l => by
    simp only [G]; rw [F0_cycle,F1_cycle]
  have sign : 0 ≤ ClockEcho.K w*ClockEcho.cap w+ClockEcho.J w*w*(1-gg m x c d/Y) := by
    have : gg m x c d/Y ≤ 1 := by rw [div_le_one yp]; linarith
    have : 0 ≤ 1-gg m x c d/Y := by linarith
    have : 0 ≤ w := by linarith
    positivity
  refine ⟨⟨gg m x c d/Y,G,P,?_,sign,straight_comb _ _ s0 s1,cyG,?_,swG,?_,?_,?_⟩⟩
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ yp]; linarith
  · intro a b l; simp only [P]; rw [F1_cycle]
  · intro a b l; simp only [P]; rw [F1_swap]
  · intro t A B C t0 t1 ha hb he ab be
    dsimp only
    have r := ord_rows m h0 h1 x q Z c d hx kp zp eq1 hq hc hd cd yp t A B C t0 t1 ha hb he ab be
    rw [← hY] at r
    have epY : 0 < (1+x)*Y := by positivity
    refine le_of_mul_le_mul_left ?_ epY
    have e : (1+x)*Y*(G A B C+(t-(1-Y)/Z)*P A B C) = F0 m x c d A B C+t*F1 m x c d A B C := by
      simp only [G,P]; field_simp; ring
    rw [e]
    refine le_trans ?_ r
    have : (1+x)*Y*(77/1000000000000) ≤ (1+x)*(77/1000000000000) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ep.le yu) (by norm_num)
    linarith
  · refine sort3 (T := fun i j l => 0 ≤ budget q Y w (u/Y) (credit w (gg m x c d/Y) (branch m))
      (ClockEcho.delta (branch m)) G (point q i) (point q j) (point q l)) ?_ ?_ ?_
    · intro i j l h; rwa [budget_swap swG]
    · intro i j l h; rwa [← cycle_budget cyG]
    intro i j l ij jl
    have T (full : Bool) := term_real m ht full i j l (sorted_mem i j l ij jl) n hn y c d x q w hy hc hd hx cd ql qh hq hw
    have t0 := T false
    have t1 := T true
    simp only [if_true,if_false,Bool.false_eq_true] at t0 t1
    rw [← hY] at t0 t1
    have b1 := surv_band ql qh i
    have b2 := surv_band ql qh j
    have b3 := surv_band ql qh l
    have ch := score_chord (branch m) _ _ c d _ _ _ hc hd cd e0.1 e0.2 e1.1 e1.2 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2
    change _ ≤ sc (branch m) Y _ _ _ at ch
    set S := c*sc (branch m) (endY m false 1 q) (surv 1 q i) (surv 1 q j) (surv 1 q l)+
        d*sc (branch m) (endY m true 1 q) (surv 1 q i) (surv 1 q j) (surv 1 q l) with hS
    -- interpolate in the common readiness
    have mid : 0 ≤ br0 (ClockEcho.K w) (ClockEcho.J w) (ClockEcho.cap w) (ClockQuad.β-ClockEcho.cut (branch m)-w) w
        Y (gg m x c d) S
        (surv 1 q i*surv 1 q j*surv 1 q l-idleF 1 (ClockEcho.dg q) i*idleF 1 (ClockEcho.dg q) j*idleF 1 (ClockEcho.dg q) l)
        (ClockEcho.joint (surv 1 q i) (surv 1 q j) (surv 1 q l) (idleF 1 (ClockEcho.dg q) i)
          (idleF 1 (ClockEcho.dg q) j) (idleF 1 (ClockEcho.dg q) l))
        (idleF 1 (ClockEcho.dg q) i*idleF 1 (ClockEcho.dg q) j*idleF 1 (ClockEcho.dg q) l)
        ((F0 m x c d (point q i) (point q j) (point q l)+(1-Y)*(ClockEcho.dg q/(21/50*(1-q)))*
          F1 m x c d (point q i) (point q j) (point q l))/(1+x)) u := by
      rcases (u0.trans ur).eq_or_lt with z|z
      · have : u = 0 := le_antisymm (z ▸ ur) u0
        rw [this]; exact t0
      · have a := mul_nonneg (sub_nonneg.mpr ur) t0
        have b := mul_nonneg u0 t1
        refine nonneg_of_mul_nonneg_right (a := roof' m q c d) ?_ z
        refine (add_nonneg a b).trans_eq ?_
        unfold br0; ring
    have coefp : 0 ≤ (ClockEcho.K w*ClockEcho.cap w+ClockEcho.J w*w)*Y-ClockEcho.J w*w*gg m x c d := by
      have := mul_nonneg sign yp.le
      have e : (ClockEcho.K w*ClockEcho.cap w+ClockEcho.J w*w*(1-gg m x c d/Y))*Y =
        (ClockEcho.K w*ClockEcho.cap w+ClockEcho.J w*w)*Y-ClockEcho.J w*w*gg m x c d := by
        have hy : gg m x c d/Y*Y = gg m x c d := div_mul_cancel₀ _ yp.ne'
        linear_combination (-(ClockEcho.J w*w))*hy
      rwa [e] at this
    have up := mul_le_mul_of_nonneg_left ch coefp
    have pf : 0 < Y*(ClockQuad.β-ClockEcho.cut (branch m)-w) := by positivity
    refine nonneg_of_mul_nonneg_right (a := Y*(ClockQuad.β-ClockEcho.cut (branch m)-w)) ?_ pf
    have iz : 1/Z = ClockEcho.dg q/(21/50*(1-q)) := by rw [← eq1]; field_simp
    unfold budget charge
    rw [X_point ql qh,X_point ql qh,X_point ql qh,B_point ql qh,B_point ql qh,B_point ql qh]
    refine (add_nonneg mid (sub_nonneg.mpr up)).trans_eq ?_
    unfold br0 credit
    rw [← iz]
    simp only [G,sc]
    set f := ClockQuad.β-ClockEcho.cut (branch m)-w
    field_simp
    ring

lemma time_pick (a b q : ℝ) (l : a ≤ q) (h : q < b) :
    0 ≤ (q-a)/(b-q) ∧ a+b*((q-a)/(b-q)) = (1+(q-a)/(b-q))*q := by
  have p : 0 < b-q := by linarith
  exact ⟨div_nonneg (by linarith) p.le,by field_simp; ring⟩


theorem covers_of_signs (H : signs) : ClockFive.covers := by
  intro q Y w u br ql q1 Yl Yh wl wu u0 ut past
  have qh : q < 1 := by linarith
  obtain ⟨kp,zp,zu,sp,eq1,eq2⟩ := ClockFive.limits ql qh
  have Lv : ClockMean.L = 29/50 := by norm_num [ClockMean.L]
  -- which list covers the point
  obtain ⟨m,hm,hb,hh,x,hx,hq⟩ : ∃ m < 8, branch m = br ∧ (high m = true ↔ 29/50+21/50*q < Y) ∧
      ∃ x : ℝ, 0 ≤ x ∧ timeH m x = (1+x)*q := by
    have go (m : ℕ) (a b : ℝ) (ea : ((lohi m).1:ℝ)/100000000 = a) (eb : ((lohi m).2:ℝ)/100000000 = b)
        (l : a ≤ q) (h : q < b) : ∃ x : ℝ, 0 ≤ x ∧ timeH m x = (1+x)*q := by
      obtain ⟨p,e⟩ := time_pick a b q l h
      refine ⟨_,p,?_⟩
      rw [← e,← ea,← eb]; simp only [timeH,cst]; push_cast; norm_num
    rcases lt_or_ge q (3/25) with c|c <;> rcases le_or_gt Y (29/50+21/50*q) with e|e <;> cases br
    · exact ⟨2,by norm_num,rfl,by simp [high,e],go 2 0 (3/25) (by norm_num [lohi]) (by norm_num [lohi]) ql.le c⟩
    · exact ⟨0,by norm_num,rfl,by simp [high,e],go 0 0 (3/25) (by norm_num [lohi]) (by norm_num [lohi]) ql.le c⟩
    · exact ⟨3,by norm_num,rfl,by simp [high,e],go 3 0 (3/25) (by norm_num [lohi]) (by norm_num [lohi]) ql.le c⟩
    · exact ⟨1,by norm_num,rfl,by simp [high,e],go 1 0 (3/25) (by norm_num [lohi]) (by norm_num [lohi]) ql.le c⟩
    · exact ⟨7,by norm_num,rfl,by simp [high,e],go 7 (3/25) (6/25) (by norm_num [lohi]) (by norm_num [lohi]) c (by linarith)⟩
    · exact ⟨4,by norm_num,rfl,by simp [high,e],go 4 (3/25) (20000008/100000000) (by norm_num [lohi]) (by norm_num [lohi]) c (by linarith)⟩
    · exact ⟨6,by norm_num,rfl,by simp [high,e],go 6 (3/25) (8/25) (by norm_num [lohi]) (by norm_num [lohi]) c (by linarith)⟩
    · exact ⟨5,by norm_num,rfl,by simp [high,e],go 5 (3/25) (8/25) (by norm_num [lohi]) (by norm_num [lohi]) c (by linarith)⟩
  obtain ⟨h0,h1,ht⟩ := H m hm
  subst hb
  have kz : ClockEcho.dg q-21/50*(1-q) = q*(269/500+461/1000*q) := by unfold ClockEcho.dg; ring
  by_cases e : high m = true
  · have eY := hh.mp e
    have tp : 0 < 21/50*(1-q) := by linarith
    have hc : 0 ≤ (1-Y)/(21/50*(1-q)) := div_nonneg (by linarith) tp.le
    have hd : 0 ≤ 1-(1-Y)/(21/50*(1-q)) := by
      rw [sub_nonneg,div_le_one tp]; linarith
    have E0 : endY m false (1:ℝ) q = 29/50+21/50*q := by
      simp only [endY,e,if_true,if_false,Bool.false_eq_true,cst]; norm_num
    have E1 : endY m true (1:ℝ) q = 1 := by simp only [endY,e,if_true]
    have yv : yy m q ((1-Y)/(21/50*(1-q))) (1-(1-Y)/(21/50*(1-q))) = Y := by
      have v : (1-Y)/(21/50*(1-q))*(21/50*(1-q)) = 1-Y := div_mul_cancel₀ _ tp.ne'
      unfold yy; rw [E0,E1]; linear_combination (-1)*v
    have r := make_rule m hm h0 h1 ht x q w u _ _ hx ql qh hq hc hd (by ring) (by rw [yv]; exact Yl)
      (by rw [yv]; exact Yh) (by rw [E0,Lv]; constructor <;> linarith) (by rw [E1,Lv]; constructor <;> norm_num) wl wu u0 (by
        unfold roof'; rw [if_pos e]
        have p := (div_le_div_iff₀ (sub_pos.mpr zu) zp).mp past
        have v : ClockEcho.dg q-21/50*(1-q) = (1-ClockEcho.elapsed q)*ClockEcho.dg q := by linarith
        rw [v,← eq1,div_mul_eq_mul_div,le_div_iff₀ (mul_pos zp kp)]
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right p kp.le).trans (le_of_eq (by ring))))
    rwa [yv] at r
  · have eY : Y ≤ 29/50+21/50*q := not_lt.mp (fun h => e (hh.mpr h))
    have tp : 0 < 21/50*q := by linarith
    have hd : 0 ≤ (Y-29/50)/(21/50*q) := div_nonneg (by linarith) tp.le
    have hc : 0 ≤ 1-(Y-29/50)/(21/50*q) := by
      rw [sub_nonneg,div_le_one tp]; linarith
    have E0 : endY m false (1:ℝ) q = 29/50 := by
      simp only [endY,e,if_false,Bool.false_eq_true,cst]; norm_num
    have E1 : endY m true (1:ℝ) q = 29/50+21/50*q := by
      simp only [endY,e,if_true,if_false,Bool.false_eq_true,cst]; norm_num
    have yv : yy m q (1-(Y-29/50)/(21/50*q)) ((Y-29/50)/(21/50*q)) = Y := by
      have v : (Y-29/50)/(21/50*q)*(21/50*q) = Y-29/50 := div_mul_cancel₀ _ tp.ne'
      unfold yy; rw [E0,E1]; linear_combination v
    have r := make_rule m hm h0 h1 ht x q w u _ _ hx ql qh hq hc hd (by ring) (by rw [yv]; exact Yl)
      (by rw [yv]; exact Yh) (by rw [E0,Lv]; constructor <;> norm_num) (by rw [E1,Lv]; constructor <;> linarith) wl wu u0 (by
        unfold roof'; rw [if_neg e,kz]
        refine (ut.trans (min_le_right _ _)).trans (le_of_eq ?_)
        field_simp)
    rwa [yv] at r
end
end LateSign

theorem condorcet_clock_late_rules_of_signs (H : LateSign.signs) : ClockFive.covers := LateSign.covers_of_signs H
