import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution

/-!
# condorcet_clock_retirement_kernel

Topic: social_choice   Node: df4585116abc

Provenance: helper lemma. OP-4157, IN-2737. Retirement times for condorcet_clock_private_drift. See state/campaigns/condorcet_four_tools/clock_duration.md, experiments 77774, 77793, 77798, 77801 and 77804.

The prefix cost for four deterministic retirement times, with the three private times sorted, equals an explicit expression in powers of the geometric survival at the retirement indices and their minima. This identity includes arbitrary common positions and ties.
-/

namespace ClockExit
noncomputable section
open Finset ClockPrivate
set_option maxHeartbeats 6000000

def geom (h : ℝ) (i n : ℕ) := (1-((1-h)^n)^i) * (h/(1-(1-h)^i))
def density (h : ℝ) (i n : ℕ) := if i = 0 then (0:ℝ) else ((1-h)^n)^i
def primitive (h Y γ : ℝ) (d i n : ℕ) :=
  (i:ℝ)/(i+1:ℝ)*geom h i n -
  γ * geom h (i+1) (min n d) +
  (1-h)^d * (1/Y/(i+1:ℝ)-γ) * (geom h i n-geom h i (min n d))

def flow (h Y γ : ℝ) (d i n : ℕ) :=
  (i:ℝ)/(i+1:ℝ)*density h i n -
    (if n < d then γ * density h (i+1) n else
      -((1-h)^d * (1/Y/(i+1:ℝ)-γ) * density h i n))

lemma geom_step {h : ℝ} (hp : 0 < h) (hs : h < 1) (i n : ℕ) :
    geom h i (n+1) = geom h i n + h*density h i n := by
  by_cases e : i = 0
  · simp [geom,density,e]
  have q := sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hs.le) (show 1-h<1 by linarith) e)
  simp only [geom,density,if_neg e,pow_succ (1-h) n,mul_pow]
  field_simp
  ring

lemma primitive_step {h : ℝ} (hp : 0 < h) (hs : h < 1) (Y γ : ℝ) (d i n : ℕ) :
    primitive h Y γ d i (n+1) = primitive h Y γ d i n + h*flow h Y γ d i n := by
  by_cases e : n < d
  · simp only [primitive,flow,if_pos e,min_eq_left e.le,min_eq_left (show n+1 ≤ d by omega),
      geom_step hp hs]
    ring
  · simp only [primitive,flow,if_neg e,min_eq_right (not_lt.mp e),
      min_eq_right (show d ≤ n+1 by omega),geom_step hp hs]
    ring

def rawKernel (h Y γ : ℝ) (d a b c n : ℕ) :=
  let f := primitive h Y γ d
  f 3 (min n a) +
    (1-h)^a * (f 2 (min n b)-f 2 (min n a)) +
    (1-h)^a*(1-h)^b * (f 1 (min n c)-f 1 (min n b)) +
    (1-h)^a*(1-h)^b*(1-h)^c * (f 0 n-f 0 (min n c))

def layer (h Y γ : ℝ) (d a b c n : ℕ) :=
  if n < a then flow h Y γ d 3 n else
    if n < b then (1-h)^a * flow h Y γ d 2 n else
      if n < c then (1-h)^a*(1-h)^b * flow h Y γ d 1 n else
        (1-h)^a*(1-h)^b*(1-h)^c * flow h Y γ d 0 n

lemma layer_step {h : ℝ} (hp : 0 < h) (hs : h < 1) (Y γ : ℝ)
    (d a b c n : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    rawKernel h Y γ d a b c (n+1) = rawKernel h Y γ d a b c n +
      h * layer h Y γ d a b c n := by
  have step (m i : ℕ) : primitive h Y γ d i (min (n+1) m) =
      primitive h Y γ d i (min n m) + if n < m then h*flow h Y γ d i n else 0 := by
    split_ifs with e
    · rw [min_eq_left (show n+1 ≤ m by omega),min_eq_left e.le,primitive_step hp hs]
    · rw [min_eq_right (show m ≤ n+1 by omega),min_eq_right (not_lt.mp e),add_zero]
  dsimp only [rawKernel,layer]
  simp only [step,primitive_step hp hs]
  split_ifs <;> first | omega | ring

lemma layer_eq (h Y γ : ℝ) (d a b c n : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    inst Y γ (atom h d) (atom h a) (atom h b) (atom h c) n = layer h Y γ d a b c n := by
  have aux (m : ℕ) :
      (atom h m).a n = (if n < m then (1-h)^n else (1-h)^m) ∧
      (atom h m).b n = (if n < m then 0 else (1-h)^m) := by
    by_cases e : n < m
    · simp [atom,e,min_eq_left e.le,not_le.mpr e]
    · simp [atom,e,not_lt.mp e]
  simp only [inst,I,A,B,(aux a).1,(aux b).1,(aux c).1,(aux d).1,
    (aux a).2,(aux b).2,(aux c).2,(aux d).2,layer,flow,density]
  split_ifs <;> first | contradiction | omega | (norm_num <;> first | contradiction | ring)

end
end ClockExit

open ClockExit Finset
set_option maxHeartbeats 6000000

theorem condorcet_clock_retirement_kernel
    (h : ℝ) (hp : 0 < h) (hs : h < 1) (Y γ : ℝ)
    (d a b c n : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    cost h n Y γ (atom h d) (atom h a) (atom h b) (atom h c) = rawKernel h Y γ d a b c n := by
  induction n with
  | zero => simp [cost,rawKernel,primitive,geom]
  | succ j ih =>
    unfold cost at *
    rw [sum_range_succ,ih,layer_eq _ _ _ _ _ _ _ _ ab bc,layer_step hp hs _ _ _ _ _ _ _ ab bc]
