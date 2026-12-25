import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope

/-!
# condorcet_clock_reciprocal

Topic: social_choice   Node: ec80ea1939b2

Provenance: helper lemma. IN-2737, OP-4157. For condorcet_clock_private_drift and the companion shared echo estimate. See state/campaigns/condorcet_four_tools/clock_residual.md, experiments 77748, 77758 and 77759.

For the four clock histories at any observation with geometric time Z each survival x satisfies (1+Z)x ≥ 1 and its inactive part is at least Zx. The private products P and Q of survivals and inactive parts satisfy P ≤ 1−Z+ZQ and (1+Z)(P−Q) ≤ 1−Z.
-/

namespace ClockReach
noncomputable section
set_option maxHeartbeats 4000000

lemma step {h s x : ℝ} (hp : 0 < h) (hs : h ≤ 1/1000)
    (sl : 0 ≤ s) (su : s ≤ 1) (xl : 58/100 ≤ x) (xu : x ≤ 1) (ih : 1 ≤ (1+s)*x) :
    1 ≤ (1+(s+h*(1-s)))*(x-h*ClockReserve.allowed (1-x)) := by
  have sp : 1/1000 + ClockReserve.allowed (1-x) ≤ x*(2*x-1) := by
    unfold ClockReserve.allowed ClockReserve.cap
    linarith only [mul_nonneg (sub_nonneg.mpr xu) (sub_nonneg.mpr xl),xu]
  have xx : 0 ≤ x*(2*x-1) := mul_nonneg (by linarith) (by linarith)
  have ub : (1-s)*(x*(2*x-1)) ≤ 1 := by
    have x1 : x*(2*x-1) ≤ 1 := by nlinarith
    exact le_trans (mul_le_of_le_one_left xx (by linarith)) x1
  have err := mul_le_mul_of_nonneg_left (le_trans
    (mul_le_of_le_one_right hp.le ub) hs) hp.le
  have go := mul_nonneg (sub_nonneg.mpr ih)
    (show 0 ≤ 1-2*h*x by nlinarith)
  have ss := mul_nonneg hp.le (sub_nonneg.mpr su)
  have ed := mul_le_mul_of_nonneg_left sp
    (mul_nonneg hp.le (show 0 ≤ 1+(s+h*(1-s)) by linarith))
  linarith only [err,go,ed,mul_nonneg hp.le (add_nonneg sl ss)]

lemma reach {s x b : ℝ} (sl : 0 ≤ s) (su : s ≤ 1) (xl : 0 ≤ b)
    (xb : 1 ≤ (1+s)*x) (hi : x ≤ 1-s+s*b) : s*x ≤ b := by
  have p : 0 ≤ (1-s)*((1+s)*x-1) :=
    mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr xb)
  -- x - (1-s) is at least s²x. At s=0 the separate inactive bound is needed.
  by_cases t : 0 < s
  · exact le_of_mul_le_mul_left (by linarith only [p,hi]) t
  · have e : s=0 := le_antisymm (not_lt.mp t) sl
    rw [e,zero_mul]
    exact xl

lemma extend {s x b P Q : ℝ} (sl : 0 ≤ s) (su : s ≤ 1)
    (bl : 0 ≤ b) (bx : b ≤ x) (hi : x ≤ 1-s+s*b) (lo : s*x ≤ b)
    (pl : 0 ≤ P) (ql : 0 ≤ Q) (qu : Q ≤ 1)
    (ub : P ≤ 1-s+s*Q) (gap : (1+s)*(P-Q) ≤ 1-s) :
    P*x ≤ 1-s+s*(Q*b) ∧ (1+s)*(P*x-Q*b) ≤ 1-s := by
  have xp := bl.trans bx
  have a := mul_le_mul_of_nonneg_right ub xp
  have c := mul_nonneg (sub_nonneg.mpr qu) (sub_nonneg.mpr bx)
  have d := mul_nonneg sl c
  refine ⟨by linarith only [a,d,hi],?_⟩
  rcases le_total ((1+s)*Q) s with v|v
  · have m := mul_le_mul_of_nonneg_right gap xp
    have t := mul_le_mul_of_nonneg_right v (sub_nonneg.mpr bx)
    linarith only [m,t,hi]
  · have m := mul_le_mul_of_nonneg_left a (show 0 ≤ 1+s by linarith)
    have t := mul_le_mul_of_nonneg_right v (sub_nonneg.mpr lo)
    linarith only [m,t,hi]

end
end ClockReach

set_option maxHeartbeats 6000000

theorem condorcet_clock_reciprocal
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (k : ℕ)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ k, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < k, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < k, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let Z := 1-(1-h)^k
    let P := x k 1*x k 2*x k 3
    let Q := z k 1*z k 2*z k 3
    (∀ i, 1 ≤ (1+Z)*x k i ∧ Z*x k i ≤ z k i) ∧
      P ≤ 1-Z+Z*Q ∧ (1+Z)*(P-Q) ≤ 1-Z := by
  intro Z P Q
  let s := fun j : ℕ => 1-(1-h)^j
  have hs : h ≤ 1/1000 := by linarith
  have sl (j) : 0 ≤ s j := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have su (j) : s j ≤ 1 := sub_le_self _ (pow_nonneg (by linarith) _)
  have se (j) : s (j+1) = s j+h*(1-s j) := by unfold s; rw [pow_succ]; ring
  have path (i) (j) (hj : j ≤ k) :
      1 ≤ (1+s j)*x j i ∧ x j i ≤ 1-s j+s j*z j i := by
    induction j with
    | zero => simp [s,start]
    | succ j ih =>
      obtain ⟨lo,hi⟩ := ih (by omega)
      obtain ⟨xl,xu,_,_,sp⟩ := bounds j (by omega) i
      unfold ClockReserve.cap at xl
      constructor
      · apply le_trans (b:=(1+s (j+1))*(x j i-h*ClockReserve.allowed (1-x j i)))
        · rw [se]; exact ClockReach.step pos hs (sl j) (su j) (by linarith) xu lo
        · apply mul_le_mul_of_nonneg_left _ (by linarith [sl (j+1)])
          rw [nextTick j hj]
          linarith only [mul_le_mul_of_nonneg_left sp pos.le]
      · have a := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1-h by linarith)
        have b := mul_le_mul_of_nonneg_left (inactive j hj i) (sl (j+1))
        rw [se] at b
        rw [nextTick j hj,se]
        linarith only [a,b]
  have l (i) := (bounds k le_rfl i).2.2.1
  have u (i) := (bounds k le_rfl i).2.2.2.1
  have v (i) := (bounds k le_rfl i).2.1
  have reach (i) : Z*x k i ≤ z k i := ClockReach.reach (sl k) (su k) (l i)
    (path i k le_rfl).1 (path i k le_rfl).2
  have g1 : (1+Z)*(x k 1-z k 1) ≤ 1-Z := by
    have a := (path 1 k le_rfl).2
    change x k 1 ≤ 1-Z+Z*z k 1 at a
    linarith only [a,reach 1]
  obtain ⟨a,b⟩ := ClockReach.extend (sl k) (su k) (l 2) (u 2) (path 2 k le_rfl).2 (reach 2) ((l 1).trans (u 1)) (l 1) ((u 1).trans (v 1)) (path 1 k le_rfl).2 g1
  exact ⟨fun i => ⟨(path i k le_rfl).1,reach i⟩, ClockReach.extend (sl k) (su k) (l 3) (u 3) (path 3 k le_rfl).2 (reach 3)
    (mul_nonneg ((l 1).trans (u 1)) ((l 2).trans (u 2))) (mul_nonneg (l 1) (l 2))
    (mul_le_one₀ ((u 1).trans (v 1)) (l 2) ((u 2).trans (v 2))) a b⟩
