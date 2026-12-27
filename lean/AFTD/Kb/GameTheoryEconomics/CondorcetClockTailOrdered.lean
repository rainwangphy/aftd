import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTailBudget

/-!
# condorcet_clock_tail_ordered

Topic: social_choice   Node: 849d0b3324ae

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, experiment 77904, state/campaigns/condorcet_four_tools/clock_tail.md. Existing comparison for condorcet_clock_private_drift.

For ordered private retirement times and a common retirement time in the unit interval truncated at Z, the trilinear price dominates the survival-scaled continuous kernel with margin 3/200000 on both branches. Common survival lies in [0.58,1].
-/

namespace ClockTail
open ClockExit
noncomputable section
set_option maxHeartbeats 32000000
set_option maxRecDepth 24000

def raw (h l m n r : ℝ) := h^4/4 + l^4/12 + l*m^3/6 + l*m*n^2/2 - l*m*n*r
def echo (h a b c : ℝ) := h^3/4 + a^3/12 + a*b^2/6 - a*b*c/2

def form0 (B : Bool) (Y h t a b c : ℝ) :=
  let T := h-t
  let A := h-a
  let D := h-b
  let E := h-c
  Y*h*echo h A D E + T*(T^3/12 + A^3/12 + A*D^2/3 - A*D*E/2) - Y*gamma B*raw h (h-t) (h-a) (h-b) (h-c)

def form1 (B : Bool) (Y h t a b c : ℝ) :=
  let T := h-t
  let A := h-a
  let D := h-b
  let E := h-c
  Y*h*echo h A D E + T*A*(T^2/6 + D^2/3 - D*E/2) - Y*gamma B*raw h (h-a) (h-t) (h-b) (h-c)

def form2 (B : Bool) (Y h t a b c : ℝ) :=
  let T := h-t
  let A := h-a
  let D := h-b
  let E := h-c
  Y*h*echo h A D E + T*A*D*(T-E)/2 - Y*gamma B*raw h (h-a) (h-b) (h-t) (h-c)

def form3 (B : Bool) (Y h t a b c : ℝ) :=
  let _T := h-t
  let A := h-a
  let D := h-b
  let E := h-c
  Y*h*echo h A D E + 0 - Y*gamma B*raw h (h-a) (h-b) (h-c) (h-t)

def degree (B : Bool) : ℕ := if B then 5 else 4

lemma eval0 (B : Bool) (Y t a b c Z : ℝ) (yp : 0 < Y)
    (ab : a ≤ b) (bc : b ≤ c) (_cz : c ≤ Z) (tz : t ≤ Z) (ta : t ≤ a) :
    Y*kernel Y (gamma B) t a b c Z = form0 B Y 1 t a b c := by
  simp only [kernel,cprim,continuous,form0,raw,echo,min_eq_right ta,min_eq_right (ta.trans ab),min_eq_right (ta.trans (ab.trans bc)),min_eq_right tz]
  norm_num
  field_simp
  ring

lemma cone0 (B side : Bool) (l m n r s : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let h := l+m+n+r+s
    let t := l
    let a := l+m
    let b := l+m+n
    let c := l+m+n+r
    h^(degree B-4)*form0 B (weight side) h t a b c + eps*h^degree B ≤
      offer B side h t (powers a) (powers b) (powers c) := by
  cases B <;> cases side <;> apply sub_nonneg.mp <;>
    simp only [degree,weight,low,form0,echo,raw,offer,gamma,list00,list01,list10,list11,
      Bool.false_eq_true,if_false,if_true,eps,sym,powers,Nat.reduceSub] <;>
    ring_nf <;> positivity

lemma eval1 (B : Bool) (Y t a b c Z : ℝ) (yp : 0 < Y)
    (_ab : a ≤ b) (bc : b ≤ c) (_cz : c ≤ Z) (tz : t ≤ Z) (at0 : a ≤ t) (tb : t ≤ b) :
    Y*kernel Y (gamma B) t a b c Z = form1 B Y 1 t a b c := by
  simp only [kernel,cprim,continuous,form1,raw,echo,min_eq_left at0,min_eq_right tb,min_eq_right (tb.trans bc),min_eq_right tz]
  norm_num
  field_simp
  ring

lemma cone1 (B side : Bool) (l m n r s : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let h := l+m+n+r+s
    let a := l
    let t := l+m
    let b := l+m+n
    let c := l+m+n+r
    h^(degree B-4)*form1 B (weight side) h t a b c + eps*h^degree B ≤
      offer B side h t (powers a) (powers b) (powers c) := by
  cases B <;> cases side <;> apply sub_nonneg.mp <;>
    simp only [degree,weight,low,form1,echo,raw,offer,gamma,list00,list01,list10,list11,
      Bool.false_eq_true,if_false,if_true,eps,sym,powers,Nat.reduceSub] <;>
    ring_nf <;> positivity

lemma eval2 (B : Bool) (Y t a b c Z : ℝ) (yp : 0 < Y)
    (ab : a ≤ b) (_bc : b ≤ c) (_cz : c ≤ Z) (tz : t ≤ Z) (bt : b ≤ t) (tc : t ≤ c) :
    Y*kernel Y (gamma B) t a b c Z = form2 B Y 1 t a b c := by
  simp only [kernel,cprim,continuous,form2,raw,echo,min_eq_left (ab.trans bt),min_eq_left bt,min_eq_right tc,min_eq_right tz]
  norm_num
  field_simp
  ring

lemma cone2 (B side : Bool) (l m n r s : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let h := l+m+n+r+s
    let a := l
    let b := l+m
    let t := l+m+n
    let c := l+m+n+r
    h^(degree B-4)*form2 B (weight side) h t a b c + eps*h^degree B ≤
      offer B side h t (powers a) (powers b) (powers c) := by
  cases B <;> cases side <;> apply sub_nonneg.mp <;>
    simp only [degree,weight,low,form2,echo,raw,offer,gamma,list00,list01,list10,list11,
      Bool.false_eq_true,if_false,if_true,eps,sym,powers,Nat.reduceSub] <;>
    ring_nf <;> positivity

lemma eval3 (B : Bool) (Y t a b c Z : ℝ) (yp : 0 < Y)
    (ab : a ≤ b) (bc : b ≤ c) (_cz : c ≤ Z) (tz : t ≤ Z) (ct : c ≤ t) :
    Y*kernel Y (gamma B) t a b c Z = form3 B Y 1 t a b c := by
  simp only [kernel,cprim,continuous,form3,raw,echo,min_eq_left ((ab.trans bc).trans ct),min_eq_left (bc.trans ct),min_eq_left ct,min_eq_right tz]
  norm_num
  field_simp
  ring

lemma cone3 (B side : Bool) (l m n r s : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let h := l+m+n+r+s
    let a := l
    let b := l+m
    let c := l+m+n
    let t := l+m+n+r
    h^(degree B-4)*form3 B (weight side) h t a b c + eps*h^degree B ≤
      offer B side h t (powers a) (powers b) (powers c) := by
  cases B <;> cases side <;> apply sub_nonneg.mp <;>
    simp only [degree,weight,low,form3,echo,raw,offer,gamma,list00,list01,list10,list11,
      Bool.false_eq_true,if_false,if_true,eps,sym,powers,Nat.reduceSub] <;>
    ring_nf <;> positivity

lemma mix_mono {Y x y u v : ℝ} (yl : low ≤ Y) (yh : Y ≤ 1)
    (xu : x ≤ u) (yv : y ≤ v) : mix Y x y ≤ mix Y u v := by
  unfold mix
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left xu (sub_nonneg.mpr yh))
    (mul_le_mul_of_nonneg_left yv (sub_nonneg.mpr yl))) (by norm_num [low])

end
end ClockTail

open ClockTail ClockExit
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem condorcet_clock_tail_ordered
    (B : Bool) (Y t a b c Z : ℝ) (yl : 58/100 ≤ Y) (yh : Y ≤ 1)
    (tl : 0 ≤ t) (al : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
    (cz : c ≤ Z) (tz : t ≤ Z) (zh : Z ≤ 1) :
    Y*kernel Y (gamma B) t a b c Z + eps ≤ price B Y t (powers a) (powers b) (powers c) := by
  have yp : 0 < Y := by linarith
  rcases le_total t a with ta|at0
  · rw [eval0 B _ _ _ _ _ _ yp ab bc cz tz ta,price]
    have edge (s : Bool) :
        form0 B (ClockTail.weight s) 1 t a b c + eps ≤ offer B s 1 t (powers a) (powers b) (powers c) := by
      have q := cone0 B s t (a-t) (b-a) (c-b) (1-c)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      dsimp only at q
      have e : t+(a-t)+(b-a)+(c-b)+(1-c) = 1 := by ring
      rw [e,one_pow,one_mul,one_pow,mul_one] at q
      rw [show t+(a-t)+(b-a)+(c-b) = c by ring] at q
      rw [show t+(a-t)+(b-a) = b by ring] at q
      rw [show t+(a-t) = a by ring] at q
      exact q
    apply le_trans _ (mix_mono yl yh (edge false) (edge true))
    simp only [mix,ClockTail.weight,low,Bool.false_eq_true,if_false,if_true,form0]
    exact le_of_eq (by ring)
  rcases le_total t b with tb|bt0
  · rw [eval1 B _ _ _ _ _ _ yp ab bc cz tz at0 tb,price]
    have edge (s : Bool) :
        form1 B (ClockTail.weight s) 1 t a b c + eps ≤ offer B s 1 t (powers a) (powers b) (powers c) := by
      have q := cone1 B s a (t-a) (b-t) (c-b) (1-c)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      dsimp only at q
      have e : a+(t-a)+(b-t)+(c-b)+(1-c) = 1 := by ring
      rw [e,one_pow,one_mul,one_pow,mul_one] at q
      rw [show a+(t-a)+(b-t)+(c-b) = c by ring] at q
      rw [show a+(t-a)+(b-t) = b by ring] at q
      rw [show a+(t-a) = t by ring] at q
      exact q
    apply le_trans _ (mix_mono yl yh (edge false) (edge true))
    simp only [mix,ClockTail.weight,low,Bool.false_eq_true,if_false,if_true,form1]
    exact le_of_eq (by ring)
  rcases le_total t c with tc|ct0
  · rw [eval2 B _ _ _ _ _ _ yp ab bc cz tz bt0 tc,price]
    have edge (s : Bool) :
        form2 B (ClockTail.weight s) 1 t a b c + eps ≤ offer B s 1 t (powers a) (powers b) (powers c) := by
      have q := cone2 B s a (b-a) (t-b) (c-t) (1-c)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      dsimp only at q
      have e : a+(b-a)+(t-b)+(c-t)+(1-c) = 1 := by ring
      rw [e,one_pow,one_mul,one_pow,mul_one] at q
      rw [show a+(b-a)+(t-b)+(c-t) = c by ring] at q
      rw [show a+(b-a)+(t-b) = t by ring] at q
      rw [show a+(b-a) = b by ring] at q
      exact q
    apply le_trans _ (mix_mono yl yh (edge false) (edge true))
    simp only [mix,ClockTail.weight,low,Bool.false_eq_true,if_false,if_true,form2]
    exact le_of_eq (by ring)
  · rw [eval3 B _ _ _ _ _ _ yp ab bc cz tz ct0,price]
    have edge (s : Bool) :
        form3 B (ClockTail.weight s) 1 t a b c + eps ≤ offer B s 1 t (powers a) (powers b) (powers c) := by
      have q := cone3 B s a (b-a) (c-b) (t-c) (1-t)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      dsimp only at q
      have e : a+(b-a)+(c-b)+(t-c)+(1-t) = 1 := by ring
      rw [e,one_pow,one_mul,one_pow,mul_one] at q
      rw [show a+(b-a)+(c-b)+(t-c) = t by ring] at q
      rw [show a+(b-a)+(c-b) = c by ring] at q
      rw [show a+(b-a) = b by ring] at q
      exact q
    apply le_trans _ (mix_mono yl yh (edge false) (edge true))
    simp only [mix,ClockTail.weight,low,Bool.false_eq_true,if_false,if_true,form3]
    exact le_of_eq (by ring)
