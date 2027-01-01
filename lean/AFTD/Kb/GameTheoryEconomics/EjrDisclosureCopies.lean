import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureCopiesLower
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureSchedule
import AFTD.Kb.GameTheoryEconomics.EjrDisclosureFork
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_disclosure_copies

Topic: social_choice   Node: 1203973fa36b

Provenance: original. Related work: OP-22, IN-3737. Deferred shared purchases for arXiv:2007.01795, Question 2. The integer-size question has full information. Compare the stronger efficiency condition of arXiv:2612.35194 and the hidden-label model of ejr_cycle_online_threshold. See experiments 97618, 97639, 97691 and 97745.

Use eleven voter types in order 0 to 10, with weights 180,180,220,190,210,190,220,179,149,21,51. Each candidate gives one hit to each endpoint of its pair. The cycle 01,12,23,34,45,56,60 has counts 1,2,1,2,2,1,2. Case true adds one candidate on each of 07,17,48. Case false instead adds one on each of (7,9),(8,10). Other counts are zero. The count vectors list the seven cycle edges in this order then the five optional pairs in this order. Pair mass is the sum of endpoint weights. A valid plan for a case and a real budget rate b is a coordinatewise nondecreasing function of real time into twelve natural counts. At all t at least zero the total purchase count is at most b times t and each count is at most both its capacity and t times its pair mass. Every pair needs at least one endpoint whose hits are at least the floor of t times the pair mass capped at the pair capacity. Every type needs at least the floor of t times its own weight capped at its total incident capacity. Use q disjoint copies with one independent Boolean case per copy. A compatible family at real total rate B gives plans for every joint vector of cases, one valid plan of rate B in each copy, sharing a total cost at most t times B for all t at least zero. Until time 1/359, strictly excluding that instant, all joint vectors must have identical purchases in each copy. Different copies need not use identical plans. Such a family exists if and only if this condition holds. There exists a natural number r at most q such that 359 times (4q+r) and 200 times (9q−r) are both at most B.
-/

open EJRDisclosureFork EJRForkCopies
namespace EJRForkCopies
def repHi : Fin 8 → ℕ := ![0,410,360,359,200,179,149,100]
def repLo : Fin 8 → ℕ := ![410,360,359,200,179,149,100,0]

noncomputable def repStage (t : ℝ) : Fin 8 :=
  if t * 410 < 1 then 0 else if t * 360 < 1 then 1 else
  if t * 359 < 1 then 2 else if t * 200 < 1 then 3 else
  if t * 179 < 1 then 4 else if t * 149 < 1 then 5 else
  if t * 100 < 1 then 6 else 7


def repPlan (redirect z : Bool) (j : Fin 8) : Counts :=
  if z then EJRDisclosureFork.plan redirect true j
  else if redirect then EJRDisclosureFork.plan true false j
  else if j ≤ 3 then EJRDisclosureFork.plan false true j
  else if j < 7 then ![1,1,1,1,1,1,1,0,0,0,1,1] else cap false

def repChecks (z : Bool) (b : ℕ) (j : Fin 8) (x : Counts) : Prop :=
  cost x * repHi j ≤ b ∧ (repHi j = 0 → cost x = 0) ∧
  (∀ i, x i ≤ cap z i ∧ x i * repHi j ≤ mass i ∧ (repHi j = 0 → x i = 0)) ∧
  (∀ i, let d := max (hit x (left i)) (hit x (right i))
        cap z i ≤ d ∨ mass i ≤ repLo j * (d + 1)) ∧
  ∀ v, hit (cap z) v ≤ hit x v ∨ weight v ≤ repLo j * (hit x v + 1)


end EJRForkCopies

theorem repChk : ∀ b z j, repChecks z 2000 j (repPlan b z j) := by
  unfold repChecks
  decide +kernel
theorem repMono : ∀ b z i j, i ≤ j → ∀ e, repPlan b z i e ≤ repPlan b z j e := by
  decide +kernel

theorem repInc : Monotone repStage := by
  intro s t h
  unfold repStage
  split_ifs <;> first | decide | linarith

theorem repTime (t : ℝ) (_ht : 0 ≤ t) :
    (repHi (repStage t) = 0 ∨ 1 ≤ t * repHi (repStage t)) ∧ t * repLo (repStage t) < 1 := by
  unfold repStage
  split_ifs
  · rw [show repHi 0 = 0 by decide, show repLo 0 = 410 by decide]
    constructor
    · left; rfl
    · norm_num; assumption
  · rw [show repHi 1 = 410 by decide, show repLo 1 = 360 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show repHi 2 = 360 by decide, show repLo 2 = 359 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show repHi 3 = 359 by decide, show repLo 3 = 200 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show repHi 4 = 200 by decide, show repLo 4 = 179 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show repHi 5 = 179 by decide, show repLo 5 = 149 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show repHi 6 = 149 by decide, show repLo 6 = 100 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num; assumption
  · rw [show repHi 7 = 100 by decide, show repLo 7 = 0 by decide]
    constructor
    · right; push_cast; linarith
    · norm_num

theorem repWorks (b z : Bool) : valid z 2000 (fun t => repPlan b z (repStage t)) := by
  refine ⟨fun _ _ h => repMono b z _ _ (repInc h), ?_⟩
  intro t ht
  let j := repStage t
  have hn : repHi j = 0 ∨ 1 ≤ t * repHi j := (repTime t ht).1
  have hl : t * repLo j < 1 := (repTime t ht).2
  have pay (a c : ℕ) (h : a * repHi j ≤ c) (hz : repHi j = 0 → a = 0) : (a : ℝ) ≤ t * c := by
    rcases hn with h0 | h1
    · rw [hz h0, Nat.cast_zero]
      positivity
    have hc : (a : ℝ) * repHi j ≤ c := by exact_mod_cast h
    calc
      (a : ℝ) ≤ a * (t * repHi j) := le_mul_of_one_le_right (by positivity) h1
      _ = t * (a * repHi j) := by ring
      _ ≤ t * c := mul_le_mul_of_nonneg_left hc ht
  have ok (a c : ℕ) (h : a ≤ repLo j * (c + 1)) : t * a < ((c + 1 : ℕ) : ℝ) := by
    have hc : (a : ℝ) ≤ repLo j * ((c + 1 : ℕ) : ℝ) := by exact_mod_cast h
    calc
      t * a ≤ t * (repLo j * ((c + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hc ht
      _ = t * repLo j * ((c + 1 : ℕ) : ℝ) := (mul_assoc _ _ _).symm
      _ < ((c + 1 : ℕ) : ℝ) := mul_lt_of_lt_one_left (by positivity) hl
  obtain ⟨hc, hz, hm, hp, hv⟩ := repChk b z j
  exact ⟨pay _ _ hc hz, fun i => ⟨(hm i).1, pay _ _ (hm i).2.1 (hm i).2.2⟩,
    fun i => (hp i).imp_right (ok _ _), fun v => (hv v).imp_right (ok _ _)⟩

theorem repSame (b : Bool) (t : ℝ) (h : t * 359 < 1) :
    repPlan b true (repStage t) = repPlan b false (repStage t) := by
  have small : repStage t ≤ 2 := by
    unfold repStage
    split_ifs <;> decide
  have agree : ∀ d : Bool, ∀ j : Fin 8, j ≤ 2 → ∀ i, repPlan d true j i = repPlan d false j i := by
    decide +kernel
  exact funext (agree b _ small)

theorem repCost (q : ℕ) (B : ℝ) (u : Fin q → Bool)
    (hB : rangeOK q (∑ i, (u i).toNat) B) (w : Fin q → Bool) (t : ℝ) (ht : 0 ≤ t) :
    (↑(∑ i, cost (repPlan (u i) (w i) (repStage t))) : ℝ) ≤ t * B := by
  have small : ∀ b z j, j ≠ 3 → j ≠ 4 →
      cost (repPlan b z j) * repHi j ≤ 1611 := by decide +kernel
  have early : ∀ b z, cost (repPlan b z 3) ≤ 4 + b.toNat := by decide +kernel
  have late : ∀ b z, cost (repPlan b z 4) + b.toNat ≤ 9 := by decide +kernel
  have none : ∀ b z j, repHi j = 0 → cost (repPlan b z j) = 0 := by decide +kernel
  let r := ∑ i, (u i).toNat
  have he : 359 * ((q : ℝ) * 4 + r) ≤ B := hB.1
  have hl : 200 * ((q : ℝ) * 9 - r) ≤ B := hB.2
  have hq : (q : ℝ) * 1611 ≤ B := by
    have hq0 : (0 : ℝ) ≤ q := by positivity
    linarith only [he, hl, hq0]
  have nonneg : 0 ≤ B := le_trans (by positivity) hq
  let C := fun (j : Fin 8) => ∑ i, cost (repPlan (u i) (w i) j)
  have total (j : Fin 8) : (C j : ℝ) * repHi j ≤ B := by
    by_cases e : j = 3
    · subst j
      have hn : C 3 ≤ q * 4 + r := by
        have h : C 3 ≤ ∑ i, (4 + (u i).toNat) := Finset.sum_le_sum fun i _ => early _ _
        simpa [r, Finset.sum_add_distrib] using h
      have hu : (C 3 : ℝ) ≤ q * (4 : ℝ) + r := by exact_mod_cast hn
      rw [show repHi 3 = 359 by decide]
      push_cast
      linarith only [he, hu]
    by_cases l : j = 4
    · subst j
      have hn : C 4 + r ≤ q * 9 := by
        have h : (∑ i, (cost (repPlan (u i) (w i) 4) + (u i).toNat)) ≤ ∑ _ : Fin q, 9 :=
          Finset.sum_le_sum fun i _ => late _ _
        simpa [C, r, Finset.sum_add_distrib] using h
      have hu : (C 4 : ℝ) + r ≤ q * (9 : ℝ) := by exact_mod_cast hn
      rw [show repHi 4 = 200 by decide]
      push_cast
      linarith only [hl, hu]
    have hn : C j * repHi j ≤ q * 1611 := by
      have h : (∑ i, cost (repPlan (u i) (w i) j) * repHi j) ≤ ∑ _ : Fin q, 1611 :=
        Finset.sum_le_sum fun i _ => small _ _ j e l
      simpa [C, Finset.sum_mul] using h
    exact le_trans (by exact_mod_cast hn) hq
  let j := repStage t
  rcases (repTime t ht).1 with zero | lower
  · have heq : C j = 0 := Finset.sum_eq_zero fun _ _ => none _ _ _ zero
    change (C j : ℝ) ≤ t * B
    rw [heq, Nat.cast_zero]
    exact mul_nonneg ht nonneg
  · calc
      (C j : ℝ) ≤ C j * (t * repHi j) := le_mul_of_one_le_right (by positivity) lower
      _ = t * (C j * repHi j) := by ring
      _ ≤ t * B := mul_le_mul_of_nonneg_left (total j) ht

theorem ejr_disclosure_copies (q : ℕ) (B : ℝ) :
    EJRForkCopies.compatible q B ↔ ∃ r : ℕ, r ≤ q ∧ rangeOK q r B := by
  classical
  refine ⟨ejr_disclosure_copies_lower q B, ?_⟩
  rintro ⟨r, hr, hrB⟩
  obtain ⟨S, _, hc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin q))) (n := r) (by simpa using hr)
  let u : Fin q → Bool := fun i => decide (i ∈ S)
  have sum : (∑ i, (u i).toNat) = r := by
    have h (i : Fin q) : (u i).toNat = if i ∈ S then 1 else 0 := by
      by_cases hi : i ∈ S <;> simp [u, hi]
    simp_rw [h]
    rw [← Finset.sum_filter]
    simpa using hc
  have hB : rangeOK q (∑ i, (u i).toNat) B := sum.symm ▸ hrB
  let F := fun (w : Fin q → Bool) (i : Fin q) (t : ℝ) => repPlan (u i) (w i) (repStage t)
  refine ⟨F, ?_, repCost q B u hB, ?_⟩
  · intro w i
    refine ⟨(repWorks (u i) (w i)).1, ?_⟩
    intro t ht
    refine ⟨?_, ((repWorks (u i) (w i)).2 t ht).2⟩
    have h : cost (F w i t) ≤ ∑ j, cost (F w j t) :=
      Finset.single_le_sum (f := fun j => cost (F w j t))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact le_trans (by exact_mod_cast h) (repCost q B u hB w t ht)
  · intro w v i t _ h
    change repPlan (u i) (w i) (repStage t) = repPlan (u i) (v i) (repStage t)
    cases w i <;> cases v i
    · rfl
    · exact (repSame _ _ h).symm
    · exact repSame _ _ h
    · rfl
