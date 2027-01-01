import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureFork
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_disclosure_schedule

Topic: social_choice   Node: f1cc116e7f1a

Provenance: helper lemma. OP-22, IN-3737. Deferred shared purchases for arXiv:2007.01795, Question 2. The integer-size question has full information. Compare the stronger efficiency condition of arXiv:2612.35194 and the hidden-label model of ejr_cycle_online_threshold. See experiments 97618 and 97639.

Use eleven voter types in order 0 to 10, with weights 180,180,220,190,210,190,220,179,149,21,51. Each candidate gives one hit to each endpoint of its pair. The cycle 01,12,23,34,45,56,60 has counts 1,2,1,2,2,1,2. Case true adds one candidate on each of 07,17,48. Case false instead adds one on each of (7,9),(8,10). Other counts are zero. The count vectors list the seven cycle edges in this order then the five optional pairs in this order. Pair mass is the sum of endpoint weights. A valid plan for a case and a real budget rate b is a coordinatewise nondecreasing function of real time into twelve natural counts. At all t at least zero the total purchase count is at most b times t and each count is at most both its capacity and t times its pair mass. Every pair needs at least one endpoint whose hits are at least the floor of t times the pair mass capped at the pair capacity. Every type needs at least the floor of t times its own weight capped at its total incident capacity. For each known case there exists a valid plan of rate 1790. There also exists a family of two plans, valid at rate 1795 in their respective cases, agreeing at nonnegative times strictly before 1/359 and each using at most k purchases at time k/1790 for every natural k at most 16.
-/

open EJRDisclosureFork
namespace EJRDisclosureFork

def feasible (z : Bool) (b : ℝ) (t : ℝ) (x : Counts) : Prop :=
  (cost x : ℝ) ≤ t * b ∧
  (∀ i, x i ≤ cap z i ∧ (x i : ℝ) ≤ t * mass i) ∧
  (∀ i, let d := max (hit x (left i)) (hit x (right i))
        cap z i ≤ d ∨ t * mass i < ((d + 1 : ℕ) : ℝ)) ∧
  ∀ v, hit (cap z) v ≤ hit x v ∨ t * weight v < ((hit x v + 1 : ℕ) : ℝ)

def valid (z : Bool) (b : ℝ) (f : ℝ → Counts) :=
  Monotone f ∧ ∀ t, 0 ≤ t → feasible z b t (f t)

def joint (b : ℝ) :=
  ∃ F : Bool → ℝ → Counts, (∀ z, valid z b (F z)) ∧
    ∀ t, 0 ≤ t → t * 359 < 1 → F true t = F false t

def hi : Fin 8 → ℕ := ![0,410,360,359,200,179,149,125]
def lo : Fin 8 → ℕ := ![410,360,359,200,179,149,125,0]

noncomputable def stage (t : ℝ) : Fin 8 :=
  if t * 410 < 1 then 0 else if t * 360 < 1 then 1 else
  if t * 359 < 1 then 2 else if t * 200 < 1 then 3 else
  if t * 179 < 1 then 4 else if t * 149 < 1 then 5 else
  if t * 125 < 1 then 6 else 7

def plan (blind z : Bool) : Fin 8 → Counts :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,1,0,0,0,0,0,0],
    if blind || !z then ![0,0,1,0,0,1,1,0,0,0,0,0] else ![1,0,1,0,0,1,0,0,0,0,0,0],
    if !z then ![0,0,1,1,0,1,1,0,0,0,0,0] else
      if blind then ![0,1,1,1,0,1,1,0,0,0,0,0] else ![1,0,1,1,0,1,0,0,0,0,0,0],
    if z then ![1,1,1,1,1,1,1,0,0,0,0,0] else ![0,1,1,1,1,1,1,0,0,0,1,1],
    if z then ![1,1,1,1,1,1,1,1,0,0,0,0] else ![0,1,1,1,1,1,1,0,0,0,1,1],
    if z then ![1,1,1,1,1,1,1,1,1,1,0,0] else ![0,1,1,1,1,1,1,0,0,0,1,1],
    cap z]

def bound (blind : Bool) : ℕ := if blind then 1795 else 1790

def checks (z : Bool) (b : ℕ) (j : Fin 8) (x : Counts) : Prop :=
  cost x * hi j ≤ b ∧ (hi j = 0 → cost x = 0) ∧
  (∀ i, x i ≤ cap z i ∧ x i * hi j ≤ mass i ∧ (hi j = 0 → x i = 0)) ∧
  (∀ i, let d := max (hit x (left i)) (hit x (right i))
        cap z i ≤ d ∨ mass i ≤ lo j * (d + 1)) ∧
  ∀ v, hit (cap z) v ≤ hit x v ∨ weight v ≤ lo j * (hit x v + 1)

end EJRDisclosureFork

theorem forkChk : ∀ b z j, checks z (bound b) j (plan b z j) := by
  unfold checks
  decide +kernel
theorem forkMono : ∀ b z i j, i ≤ j → ∀ e, plan b z i e ≤ plan b z j e := by
  decide +kernel

theorem forkInc : Monotone stage := by
  intro s t h
  unfold stage
  split_ifs <;> first | decide | linarith

theorem forkTime (t : ℝ) (_ht : 0 ≤ t) :
    (hi (stage t) = 0 ∨ 1 ≤ t * hi (stage t)) ∧ t * lo (stage t) < 1 := by
  unfold stage
  split_ifs
  · rw [show hi 0 = 0 by decide, show lo 0 = 410 by decide]
    constructor
    · left; rfl
    · norm_num; assumption
  · rw [show hi 1 = 410 by decide, show lo 1 = 360 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show hi 2 = 360 by decide, show lo 2 = 359 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show hi 3 = 359 by decide, show lo 3 = 200 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show hi 4 = 200 by decide, show lo 4 = 179 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show hi 5 = 179 by decide, show lo 5 = 149 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show hi 6 = 149 by decide, show lo 6 = 125 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show hi 7 = 125 by decide, show lo 7 = 0 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num

theorem forkWorks (b z : Bool) : valid z (bound b) (fun t => plan b z (stage t)) := by
  refine ⟨fun _ _ h => forkMono b z _ _ (forkInc h), ?_⟩
  intro t ht
  let j := stage t
  have hn : hi j = 0 ∨ 1 ≤ t * hi j := (forkTime t ht).1
  have hl : t * lo j < 1 := (forkTime t ht).2
  have pay (a c : ℕ) (h : a * hi j ≤ c) (hz : hi j = 0 → a = 0) : (a : ℝ) ≤ t * c := by
    rcases hn with h0 | h1
    · rw [hz h0, Nat.cast_zero]
      positivity
    have hc : (a : ℝ) * hi j ≤ c := by exact_mod_cast h
    calc
      (a : ℝ) ≤ a * (t * hi j) := le_mul_of_one_le_right (by positivity) h1
      _ = t * (a * hi j) := by ring
      _ ≤ t * c := mul_le_mul_of_nonneg_left hc ht
  have ok (a c : ℕ) (h : a ≤ lo j * (c + 1)) : t * a < ((c + 1 : ℕ) : ℝ) := by
    have hc : (a : ℝ) ≤ lo j * ((c + 1 : ℕ) : ℝ) := by exact_mod_cast h
    calc
      t * a ≤ t * (lo j * ((c + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hc ht
      _ = t * lo j * ((c + 1 : ℕ) : ℝ) := (mul_assoc _ _ _).symm
      _ < ((c + 1 : ℕ) : ℝ) := mul_lt_of_lt_one_left (by positivity) hl
  obtain ⟨hc, hz, hm, hp, hv⟩ := forkChk b z j
  exact ⟨pay _ _ hc hz, fun i => ⟨(hm i).1, pay _ _ (hm i).2.1 (hm i).2.2⟩,
    fun i => (hp i).imp_right (ok _ _), fun v => (hv v).imp_right (ok _ _)⟩

theorem forkInteger (k c : ℕ) (hk : k ≤ 16)
    (hc : (c : ℝ) ≤ (k : ℝ) / 1790 * 1795) : c ≤ k := by
  have hm : (k : ℝ) ≤ 16 := by exact_mod_cast hk
  have lt : (c : ℝ) < (k : ℝ) + 1 := by linarith only [hm, hc]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast lt)
theorem forkSame (t : ℝ) (h : t * 359 < 1) :
    plan true true (stage t) = plan true false (stage t) := by
  have small : stage t ≤ 2 := by
    unfold stage
    split_ifs <;> decide
  have agree : ∀ j : Fin 8, j ≤ 2 → ∀ i, plan true true j i = plan true false j i := by
    decide +kernel
  exact funext (agree _ small)

theorem ejr_disclosure_schedule :
    (∀ z, ∃ f, valid z 1790 f) ∧
    ∃ F : Bool → ℝ → Counts, (∀ z, valid z 1795 (F z)) ∧
      (∀ t, 0 ≤ t → t * 359 < 1 → F true t = F false t) ∧
      (∀ z (k : ℕ), k ≤ 16 → cost (F z (k / 1790)) ≤ k) := by
  let F := fun z t => plan true z (stage t)
  have good (z) : valid z 1795 (F z) := by
    have b : (↑(bound true) : ℝ) = 1795 := by norm_num [bound]
    rw [← b]
    exact forkWorks true z
  refine ⟨fun z => ⟨fun t => plan false z (stage t), ?_⟩, F, good, fun t _ h => forkSame t h, ?_⟩
  · have b : (↑(bound false) : ℝ) = 1790 := by norm_num [bound]
    rw [← b]
    exact forkWorks false z
  · intro z k hk
    exact forkInteger k _ hk (((good z).2 (k / 1790) (by positivity)).1)
