import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceWindowSmallItems
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape

/-!
# mixed_manna_price_window_single_weight_limit

Topic: fair_division   Node: 4b63b7848369

Provenance: helper lemma. OP-13, arXiv:1807.10684. Limit of the one-weight route for mixed_manna_price_window_small_residual. Experiments 85323 and 85335. The supplied family also tests mixed_manna_price_window_small_items.

For each n ≥ 7 there is a three-agent maximizing square with weakly common signs and the full failure pattern of the price window. Two common pivots have values 5n and −8n. The other items are n chores with costs (2,4,3) at agent 0 and n chores with costs (4,4,3) at agent 2. All nonpivot absolute bids are at most four. A complete EF1 Pareto-efficient allocation meets the window floors. However, no EF1 allocation can both leave the two pivots at agent 2 and assign every nonpivot to a maximizer of weighted bids with positive weights equal for agents 1 and 2.
-/

set_option maxHeartbeats 2600000
namespace MannaTiny
open Finset MixedManna MannaSplit MannaWindow
abbrev M (n : ℕ) := Fin (2+(n+n))
def ix (n : ℕ) : Fin 2 ⊕ Fin n ⊕ Fin n ≃ M n :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
def pos (n : ℕ) : M n := ix n (.inl 0)
def neg (n : ℕ) : M n := ix n (.inl 1)
def tab (n : ℕ) (i : Fin 3) (t : M n) : ℝ :=
  Sum.elim (fun a => if a = 0 then 5*(n:ℝ) else -8*(n:ℝ))
    (Sum.elim (fun _ => if i = 0 then -2 else if i = 1 then -4 else -3)
      (fun _ => if i = 2 then -3 else -4)) ((ix n).symm t)
def sq (n : ℕ) (a b : Bool) (t : M n) : Fin 3 :=
  Sum.elim (fun x => if x = 0 then (if a then 0 else 2) else (if b then 1 else 2))
    (Sum.elim (fun _ => 0) (fun _ => 2)) ((ix n).symm t)

theorem parts (n : ℕ) (t : M n) :
    t = pos n ∨ t = neg n ∨ (∃ x : Fin n, t = ix n (.inr (.inl x))) ∨
      (∃ x : Fin n, t = ix n (.inr (.inr x))) := by
  obtain ⟨x,rfl⟩ := (ix n).surjective t
  rcases x with x|x|x
  · fin_cases x <;> simp [pos,neg]
  · exact Or.inr (Or.inr (Or.inl ⟨x,rfl⟩))
  exact Or.inr (Or.inr (Or.inr ⟨x,rfl⟩))

theorem atVal (n : ℕ) (a b : Bool) (i j : Fin 3) :
    value (tab n) (sq n a b) i j =
      (if (if a then (0:Fin 3) else 2) = j then 5*(n:ℝ) else 0) +
      (if (if b then (1:Fin 3) else 2) = j then -8*(n:ℝ) else 0) +
      (if 0 = j then (n:ℝ)*(if i = 0 then -2 else if i = 1 then -4 else -3) else 0) +
      (if 2 = j then (n:ℝ)*(if i = 2 then -3 else -4) else 0) := by
  simp only [value,allocation_bundle,sum_filter]
  rw [← Equiv.sum_comp (ix n),Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  simp [tab,sq,add_assoc]

theorem nt20 : (2 : Fin 3) ≠ 0 := by decide
theorem nt21 : (2 : Fin 3) ≠ 1 := by decide
theorem nt01 : (0 : Fin 3) ≠ 1 := by decide

theorem cells (n : ℕ) (hn : 7 ≤ n) :
    MannaCycle.same (tab n) ∧ cell (tab n) (pos n) (neg n) (sq n) ∧ pattern (tab n) (sq n) := by
  have h : (7:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun t => decide (t = pos n),?_⟩
    intro i t
    rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;>
      fin_cases i <;> simp [nt20,nt20.symm,nt21,nt21.symm,nt01.symm,Fin.reduceFinMk,pos,neg,tab]
  · refine ⟨by simp [pos,neg],fun _ _ => by simp [pos,sq],fun _ _ => by simp [neg,sq],?_,?_⟩
    · intro a b t hp hq
      rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;> simp_all only [ne_eq,not_true_eq_false] <;> simp [sq]
    intro a b t i
    rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;> fin_cases i <;> norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,sq,tab,pos,neg] <;> split <;> norm_num
  refine ⟨?_,Or.inr ?_,Or.inl ?_,Or.inl ?_⟩
  all_goals
    constructor
    · norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,atVal] <;> linarith
    intro t _
    rw [erase_value,erase_value,atVal,atVal]
    rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;> norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,sq,tab,pos,neg] <;> linarith

theorem avoid (n : ℕ) (_hn : 7 ≤ n) (i : Fin 3) (S : Finset (M n))
    (hc : neg n ∈ S) :
    (∑ t ∈ S, tab n i t) ≤ -8*(n:ℝ) + if pos n ∈ S then 5*(n:ℝ) else 0 := by
  have l : ∑ t ∈ S, tab n i t ≤ ∑ t ∈ S, ((if t = neg n then -8*(n:ℝ) else 0) +
      (if t = pos n then 5*(n:ℝ) else 0)) := by
    refine sum_le_sum fun t _ => ?_
    rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;> fin_cases i <;> simp [nt20,nt20.symm,nt21,nt21.symm,nt01.symm,Fin.reduceFinMk,tab,pos,neg]
  simpa [sum_add_distrib,sum_ite_eq',hc] using l

theorem yes (n : ℕ) (hn : 7 ≤ n) : rescue (tab n) (sq n) := by
  obtain ⟨s,hc,bad,_⟩ := cells n hn
  have hr : (7:ℝ) ≤ n := by exact_mod_cast hn
  refine mixed_manna_price_window_small_items _ _ _ _ _ s hc bad (-3*n) (-3*n)
    (Or.inl ?_) (Or.inr ⟨4,by norm_num,?_,?_⟩) ?_ ?_ ?_
  · norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,atVal] <;> linarith
  · intro t ht
    rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;> norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,sq,tab,pos,neg] at *
  · norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,atVal] <;> linarith
  · intro S h
    exact (avoid n hn 0 S h).trans (by split <;> linarith)
  · intro S h
    exact (avoid n hn 1 S h).trans (by split <;> linarith)
  intro S h e
  refine (avoid n hn 2 S h).trans_lt ?_
  rw [if_neg e]
  norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,atVal] <;> linarith

theorem no (n : ℕ) (hn : 7 ≤ n) (B : M n → Fin 3)
    (bg : B (pos n) = 2) (bc : B (neg n) = 2)
    (hold : ∀ t, t ≠ pos n → t ≠ neg n → B t = 1 → tab n 2 t ≤ tab n 1 t) :
    ¬ fair (tab n) B := by
  intro hf
  have hr : (7:ℝ) ≤ n := by exact_mod_cast hn
  have one (t) : B t ≠ 1 := by
    intro e
    have p : t ≠ pos n := by rintro rfl; simp [bg] at e
    have q : t ≠ neg n := by rintro rfl; simp [bc] at e
    have l := hold t p q e
    rcases parts n t with a|a|⟨x,rfl⟩|⟨x,rfl⟩
    · exact p a
    · exact q a
    · norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,tab] at l
    norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,tab] at l
  have empty (i) : value (tab n) B i 1 = 0 := by simp [value,allocation_bundle,one]
  have bound0 : -4 ≤ value (tab n) B 0 0 := by
    rcases hf 0 1 with e|⟨t,_,e⟩
    · rw [empty] at e; linarith
    rw [erase_value,erase_value,empty,if_neg (one t)] at e
    by_cases h : B t = 0
    · rw [if_pos h] at e
      have l : -4 ≤ tab n 0 t := by
        rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩
        · exact (nt20 (bg.symm.trans h)).elim
        · exact (nt20 (bc.symm.trans h)).elim
        all_goals norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,tab]
      linarith
    rw [if_neg h] at e
    linarith
  have bound2 : -8*(n:ℝ) ≤ value (tab n) B 2 2 := by
    rcases hf 2 1 with e|⟨t,_,e⟩
    · rw [empty] at e; linarith
    rw [erase_value,erase_value,empty,if_neg (one t)] at e
    have l : -8*(n:ℝ) ≤ tab n 2 t := by
      rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩ <;> norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,tab,pos,neg] <;> linarith
    split at e <;> linarith
  have price : 3 * value (tab n) B 0 0 ≤ 2 * value (tab n) B 2 0 := by
    unfold value
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun t ht => ?_
    have e : B t = 0 := (mem_filter.mp ht).2
    rcases parts n t with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩
    · exact (nt20 (bg.symm.trans e)).elim
    · exact (nt20 (bc.symm.trans e)).elim
    all_goals norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,tab]
  have total : value (tab n) B 2 0 + value (tab n) B 2 1 + value (tab n) B 2 2 =
      -9*(n:ℝ) := by
    have p : (∑ j, value (tab n) B 2 j) = ∑ t, tab n 2 t := by
      simp only [value,allocation_bundle,sum_filter]
      rw [sum_comm]; simp
    rw [← Fin.sum_univ_three (value (tab n) B 2),p,← Equiv.sum_comp (ix n),
      Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
    norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,tab]; ring
  linarith only [price,empty 2,total,bound0,bound2,hr]
end MannaTiny

open MannaTiny MannaWindow MixedManna

theorem mixed_manna_price_window_single_weight_limit (n : ℕ) (hn : 7 ≤ n) :
    MannaCycle.same (tab n) ∧ cell (tab n) (pos n) (neg n) (sq n) ∧
    tab n 2 (pos n) = 5*(n:ℝ) ∧ tab n 2 (neg n) = -8*(n:ℝ) ∧
    (∀ i t, t ≠ pos n → t ≠ neg n → |tab n i t| ≤ 4) ∧
    pattern (tab n) (sq n) ∧ rescue (tab n) (sq n) ∧
    ∀ (B : M n → Fin 3) (w : Fin 3 → ℝ), (∀ i, 0 < w i) → w 1 = w 2 →
      B (pos n) = 2 → B (neg n) = 2 →
      (∀ t, t ≠ pos n → t ≠ neg n → ∀ i, w i * tab n i t ≤ w (B t) * tab n (B t) t) →
      ¬ fair (tab n) B := by
  obtain ⟨hs,hc,pat⟩ := cells n hn
  refine ⟨hs,hc,by simp [tab,pos],by simp [tab,neg],?_,pat,yes n hn,?_⟩
  · intro i t p q
    rcases parts n t with a|a|⟨x,rfl⟩|⟨x,rfl⟩
    · exact (p a).elim
    · exact (q a).elim
    all_goals fin_cases i <;> norm_num [nt20,nt20.symm,nt21,nt21.symm,nt01,nt01.symm,Fin.reduceFinMk,tab] <;> split <;> norm_num
  intro B w p eq bg bc top
  apply MannaTiny.no n hn B bg bc
  intro t tg tc e
  have h := top t tg tc 2
  rw [e,eq] at h
  exact le_of_mul_le_mul_left h (p 2)
