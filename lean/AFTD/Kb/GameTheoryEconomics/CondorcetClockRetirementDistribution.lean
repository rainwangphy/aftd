import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression

/-!
# condorcet_clock_retirement_distribution

Topic: social_choice   Node: 2d6d489eb0cf

Provenance: helper lemma. OP-4157, IN-2737. Retirement times for condorcet_clock_private_drift. See state/campaigns/condorcet_four_tools/clock_duration.md, experiments 77774, 77793, 77798, 77801 and 77804.

Every finite clock with increasing inactivity is an exact mixture of deterministic retirement times. Each atom follows the geometric survival until its retirement index, after which its entire surviving mass is inactive. The extra atom represents readiness through the observation.
-/

namespace ClockExit
open Finset ClockPrivate
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def atom (h : ℝ) (m : ℕ) : Stream :=
  ⟨fun j => (1-h)^(min j m), fun j => if m ≤ j then (1-h)^m else 0⟩
def mean (n : ℕ) (w f : ℕ → ℝ) : ℝ := ∑ m ∈ range (n+2), w m * f m

structure Law (h : ℝ) (n : ℕ) (s : Stream) (w : ℕ → ℝ) : Prop where
  pos : ∀ m < n+2, 0 ≤ w m
  mass : ∑ m ∈ range (n+2), w m = 1
  surv : ∀ j ≤ n, mean n w (fun m => (atom h m).a j) = s.a j
  off : ∀ j ≤ n, mean n w (fun m => (atom h m).b j) = s.b j

variable {h : ℝ} {n : ℕ} {s : Stream} {w : ℕ → ℝ}

lemma const_mean (p : ∑ m ∈ range (n+2), w m = 1) (a : ℝ) :
    mean n w (fun _ => a) = a := by simp only [mean, ← sum_mul,p,one_mul]

lemma mean_plus (n : ℕ) (w f g : ℕ → ℝ) :
    mean n w (fun m => f m + g m) = mean n w f + mean n w g := by
  simp only [mean,mul_add,sum_add_distrib]
lemma mean_minus (n : ℕ) (w f g : ℕ → ℝ) :
    mean n w (fun m => f m - g m) = mean n w f - mean n w g := by
  simp only [mean,mul_sub,sum_sub_distrib]
lemma mean_smul (n : ℕ) (w f : ℕ → ℝ) (c : ℝ) :
    mean n w (fun m => c * f m) = c * mean n w f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma mean_mono (p : Law h n s w) {f g : ℕ → ℝ} (a : ∀ m < n+2, f m ≤ g m) :
    mean n w f ≤ mean n w g :=
  sum_le_sum fun m t => mul_le_mul_of_nonneg_left (a m (mem_range.mp t)) (p.pos m (mem_range.mp t))

lemma atom_step (h : ℝ) (m j : ℕ) :
    (atom h m).a (j+1) = (1-h)*(atom h m).a j + h*(atom h m).b j := by
  by_cases e : m ≤ j
  · simp only [atom,min_eq_right e,min_eq_right (show m ≤ j+1 by omega),if_pos e]
    ring
  · simp only [atom,min_eq_left (show j ≤ m by omega),min_eq_left (show j+1 ≤ m by omega),
      if_neg e,pow_succ]
    ring

def tail (h : ℝ) (n : ℕ) (s : Stream) : ℕ → ℝ
  | 0 => 1
  | j+1 => if j ≤ n then (s.a j - s.b j)/(1-h)^j else 0

lemma tail_mono (hv : valid h n s) (_hp : 0 < h) (hs : h < 1) (m : ℕ) :
    tail h n s (m+1) ≤ tail h n s m := by
  obtain ⟨start,rangeS,inc,step⟩ := hv
  cases m with
  | zero =>
    simp only [tail,zero_le,if_true,pow_zero,div_one,start]
    exact sub_le_self _ (rangeS 0 (Nat.zero_le n)).1
  | succ j =>
    have rp := sub_pos.mpr hs
    simp only [tail]
    by_cases e : j+1 ≤ n
    · have b := step j e
      have c := inc j e
      rw [if_pos e,if_pos (show j ≤ n by omega),pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
      have f : s.a (j+1) - s.b (j+1) ≤ (s.a j - s.b j)*(1-h) := by linarith only [b,c]
      linarith only [mul_le_mul_of_nonneg_right f (pow_nonneg rp.le j)]
    · rw [if_neg e]
      split_ifs with a
      · exact div_nonneg (sub_nonneg.mpr (rangeS _ a).2.1) (pow_nonneg rp.le _)
      · exact le_rfl

lemma telesc (u : ℕ → ℝ) (t : ℕ) :
    ∑ m ∈ range t, (u m-u (m+1)) = u 0 - u t := by
  induction t with
  | zero => simp
  | succ i ih => rw [sum_range_succ,ih]; ring

lemma tail_readiness (hs : h < 1) (n : ℕ) (s : Stream) (j : ℕ) (hj : j ≤ n) :
    let w := fun m => tail h n s m - tail h n s (m+1)
    mean n w (fun m => (atom h m).a j) - mean n w (fun m => (atom h m).b j) =
      s.a j - s.b j := by
  let g := fun m => tail h n s (max (j+1) m)
  dsimp only
  rw [← mean_minus,mean]
  calc
    _ = ∑ m ∈ range (n+2), (1-h)^j * (g m - g (m+1)) := by
      refine sum_congr rfl fun m _ => ?_
      by_cases e : m ≤ j
      · simp only [g,atom,min_eq_right e,if_pos e,max_eq_left (show m ≤ j+1 by omega),
          max_eq_left (show m+1 ≤ j+1 by omega),sub_self,mul_zero]
      · simp only [g,atom,min_eq_left (show j ≤ m by omega),if_neg e,
          max_eq_right (show j+1 ≤ m by omega),max_eq_right (show j+1 ≤ m+1 by omega)]
        ring
    _ = _ := by
      rw [← mul_sum,telesc]
      simp only [g,max_eq_left (Nat.zero_le (j+1)),max_eq_right (show j+1 ≤ n+2 by omega),
        tail,if_pos hj,if_neg (show ¬n+1 ≤ n by omega),sub_zero]
      exact mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hs)))

end
end ClockExit

open ClockPrivate ClockExit Finset
set_option maxHeartbeats 5000000

theorem condorcet_clock_retirement_distribution
    (h : ℝ) (hp : 0 < h) (hs : h < 1) (n : ℕ) (s : Stream) (hv : valid h n s) :
    ∃ w, Law h n s w := by
  let w := fun m => ClockExit.tail h n s m - ClockExit.tail h n s (m+1)
  have mass : ∑ m ∈ range (n+2), w m = 1 := by
    dsimp only [w]
    rw [telesc]
    simp [ClockExit.tail]
  have live (j : ℕ) (hj : j ≤ n) :
      mean n w (fun m => (atom h m).a j) - mean n w (fun m => (atom h m).b j) =
        s.a j - s.b j := tail_readiness hs n s j hj
  have main (j : ℕ) (hj : j ≤ n) : mean n w (fun m => (atom h m).a j) = s.a j := by
    induction j with
    | zero =>
      rw [hv.1]
      simpa [atom] using const_mean mass 1
    | succ j ih =>
      have r := ih (by omega)
      have q := live j (by omega)
      simp_rw [atom_step]
      rw [mean_plus,mean_smul,mean_smul,hv.2.2.2 j hj]
      rw [r] at q ⊢
      rw [show mean n w (fun m => (atom h m).b j) = s.b j by linarith only [q]]
  refine ⟨w,fun m _ => sub_nonneg.mpr (tail_mono hv hp hs m),mass,main,?_⟩
  intro j hj
  linarith only [live j hj,main j hj]
