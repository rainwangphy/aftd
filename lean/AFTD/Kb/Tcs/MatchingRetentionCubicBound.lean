import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionStableRanks

/-!
# matching_retention_cubic_bound

Topic: combinatorics   Node: 55a6acda56b0

Provenance: original. Related work: IN-3305, OP-4566. Partial bound toward arXiv:1801.05471 Conjecture 3. Compare arXiv:2603.18948 Theorem 1.2. Experiment 90389.

For a nonempty ground set of n vertices and any family of nonempty edges with matching number at most p inside the ground set, the fraction of subsets retaining a matching of size p is at most the reciprocal of p+1+(p³−p)/(6n).
-/

namespace Retain.Reserve
open Finset
variable {V : Type} [DecidableEq V]

lemma cube_center (W : Finset V) (f : Finset V → ℝ) :
    ∃ m : ℝ, 2 * (∑ X ∈ W.powerset, (f X - m)^2) ≤
      ∑ i ∈ W, ∑ X ∈ W.powerset, (f X - f (X.erase i))^2 := by
  induction W using Finset.induction_on generalizing f with
  | empty => exact ⟨f ∅, by simp⟩
  | @insert v W hv ih =>
    let g := fun X : Finset V => (f X + f (insert v X)) / 2
    obtain ⟨m,h⟩ := ih g
    have prev : 2 * (∑ i ∈ W, ∑ X ∈ W.powerset, (g X - g (X.erase i))^2) ≤
        ∑ i ∈ W, ∑ X ∈ (insert v W).powerset, (f X - f (X.erase i))^2 := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [sum_powerset_insert hv, ← sum_add_distrib, Finset.mul_sum]
      refine sum_le_sum fun X _ => ?_
      have d : v ≠ i := fun e => hv (e ▸ hi)
      rw [erase_insert_of_ne d]
      unfold g
      linarith only [sq_nonneg ((f X - f (X.erase i)) -
        (f (insert v X) - f (insert v (X.erase i))))]
    have eq : 2 * (∑ X ∈ (insert v W).powerset, (f X - m)^2) =
        (∑ X ∈ (insert v W).powerset, (f X - f (X.erase v))^2) +
          4 * (∑ X ∈ W.powerset, (g X - m)^2) := by
      rw [sum_powerset_insert hv, sum_powerset_insert hv, ← sum_add_distrib, ← sum_add_distrib,
        Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun X hx => ?_
      have vx : v ∉ X := fun t => hv (mem_powerset.mp hx t)
      rw [erase_insert vx, erase_eq_of_notMem vx]
      unfold g
      ring
    refine ⟨m,?_⟩
    rw [sum_insert hv,eq]
    linarith only [prev,h]

lemma progression (p : ℕ) (m : ℝ) :
    (p : ℝ)^3 - p ≤ 12 * ∑ i ∈ range p, ((i : ℝ) - m)^2 := by
  have eq : 12 * (∑ i ∈ range p, ((i : ℝ) - m)^2) =
      (p : ℝ)^3 - p + 3 * p * (p-1-2*m)^2 := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [sum_range_succ, mul_add,ih]
      push_cast
      ring
  rw [eq]
  exact le_add_of_nonneg_right (by positivity)

end Retain.Reserve
namespace Retain.Reserve
open Finset
variable {V : Type} [DecidableEq V] {H : Finset (Finset V)} {W : Finset V} {p : ℕ}

lemma energy_bound (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) (v : V) :
    (∑ X ∈ W.powerset, ((clipped H p X : ℝ) - clipped H p (X.erase v))^2) +
      (p+1 : ℝ) * total H W p ≤ (2:ℝ)^W.card := by
  classical
  let K (X : Finset V) := level H X ∈ range (p+1) ∧ clipped H p (X.erase v) = clipped H p X
  have h : (p+1) * total H W p ≤ (W.powerset.filter K).card := by
    simpa only [card_range] using
      matching_retention_stable_ranks H W p hne hp v (range (p+1))
        (fun j hj => Nat.le_of_lt_succ (mem_range.mp hj))
  have h' : (p+1 : ℝ) * total H W p ≤ ((W.powerset.filter K).card : ℝ) := by
    exact_mod_cast h
  refine (add_le_add le_rfl h').trans ?_
  have eq : ((W.powerset.filter K).card : ℝ) =
      ∑ X ∈ W.powerset, if K X then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  have tot : (2 : ℝ)^W.card = ∑ _X ∈ W.powerset, (1:ℝ) := by simp
  rw [eq,tot, ← sum_add_distrib]
  refine sum_le_sum fun X hx => ?_
  have z := lose_one H X v
  by_cases h₀ : K X
  · rw [if_pos h₀,h₀.2]
    simp
  · rw [if_neg h₀,add_zero]
    have h1 : clipped H p X = clipped H p (X.erase v) ∨
        clipped H p X = clipped H p (X.erase v)+1 := by unfold clipped; omega
    rcases h1 with r|r <;> rw [r] <;> push_cast <;> nlinarith

lemma spread (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) (v : V) (m : ℝ) :
    (total H W p : ℝ) * ((p:ℝ)^3 - p) ≤
      12 * (∑ X ∈ W.powerset, ((clipped H p X : ℝ) - m)^2) := by
  let F := fun j : ℕ => W.powerset.filter fun X => level H X = j
  let g := fun X : Finset V => ((clipped H p X : ℝ)-m)^2
  have pair : Set.PairwiseDisjoint (↑(range p) : Set ℕ) F := by
    intro i _ j _ neq
    exact disjoint_left.mpr (fun _ u w => neq
      ((mem_filter.mp u).2.symm.trans (mem_filter.mp w).2))
  have one (j : ℕ) (hj : j ∈ range p) :
      (total H W p : ℝ) * ((j:ℝ)-m)^2 ≤ ∑ X ∈ F j, g X := by
    have lt := mem_range.mp hj
    have h := matching_retention_stable_ranks H W p hne hp v {j} (by simp; omega)
    rw [card_singleton,one_mul] at h
    have size : total H W p ≤ (F j).card := by
      refine h.trans (card_le_card ?_)
      intro X hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,mem_singleton.mp (mem_filter.mp hx).2.1⟩
    have e : (∑ X ∈ F j, g X) = ∑ _X ∈ F j, ((j:ℝ)-m)^2 := by
      refine sum_congr rfl fun X hx => ?_
      have l : level H X = j := (mem_filter.mp hx).2
      have c : clipped H p X = j := by unfold clipped; omega
      simp only [g,c]
    rw [e,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (sq_nonneg _)
  have h := sum_le_sum one
  rw [← mul_sum,← sum_biUnion pair] at h
  have all : (∑ X ∈ (range p).biUnion F, g X) ≤ ∑ X ∈ W.powerset, g X := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact biUnion_subset.mpr (fun j _ => filter_subset _ _)
    · exact fun _ _ _ => sq_nonneg _
  have c := mul_le_mul_of_nonneg_left (progression p m)
    (Nat.cast_nonneg (α := ℝ) (total H W p))
  rw [mul_left_comm (total H W p : ℝ) 12] at c
  exact c.trans (mul_le_mul_of_nonneg_left (h.trans all) (by norm_num))

end Retain.Reserve

open Finset Retain Retain.Reserve in
theorem matching_retention_cubic_bound {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (hw : W.Nonempty)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) :
    (6 * W.card * (p+1) + p^3) * total H W p ≤
      6 * W.card * 2^W.card + p * total H W p := by
  obtain ⟨v,_⟩ := hw
  let f := fun X : Finset V => (clipped H p X : ℝ)
  obtain ⟨m,cen⟩ := cube_center W f
  have s := spread hne hp v m
  have h := sum_le_sum (s := W) (fun i _ => energy_bound hne hp i)
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have z : (6 * (W.card : ℝ) * (p+1) + (p:ℝ)^3) * total H W p ≤
      6 * W.card * (2:ℝ)^W.card + p * (total H W p : ℝ) := by
    unfold f at cen
    linarith only [s,cen,h]
  exact_mod_cast z
