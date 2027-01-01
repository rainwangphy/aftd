import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairDeleteCuts
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rank_pair_delete_minimum

Topic: social_choice   Node: ccb606973f63

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Reduction by deleting the minimum pair in a rank inventory.

Consider one or two copies of each rank L through M, with strict targets, matching mass and total, all shortfall inequalities, and every singleton r satisfying L+r at most the smallest target. If the minimum equals a+b with a≤b both doubled or a=L and b doubled, and a=b only at L, removing these slots and that target gives another instance of the same type. Any solution of that smaller instance extends.
-/

open Finset
namespace RankPeel

def Fits {n : ℕ} (L M : ℕ) (T : Fin n → ℕ) (w : ℕ → ℕ) : Prop :=
  ∃ A B : Fin n → ℕ, (∀ i, A i + B i = T i) ∧
    ∀ f : ℕ → ℕ, (∑ i, (f (A i) + f (B i))) = ∑ r ∈ Icc L M, w r * f r

structure Valid {n : ℕ} (L M : ℕ) (T : Fin n → ℕ) (w : ℕ → ℕ) : Prop where
  inc : StrictMono T
  bounds : ∀ r ∈ Icc L M, 1 ≤ w r ∧ w r ≤ 2
  count : ∑ r ∈ Icc L M, w r = 2*n
  total : ∑ i, T i = ∑ r ∈ Icc L M, w r * r
  cuts : ∀ u, (∑ i, (2*u - T i)) ≤ ∑ r ∈ Icc L M, w r * (u-r)
  singles : ∀ r ∈ Icc L M, w r = 1 → ∀ i, L+r ≤ T i

end RankPeel
open RankPeel

theorem rank_pair_delete_minimum {n L M a b : ℕ} {T : Fin (n+1) → ℕ} {w : ℕ → ℕ}
    (v : Valid L M T w) (aa : L ≤ a) (ab : a ≤ b) (bb : b ≤ M)
    (first : T 0 = a+b) (ok : a = L ∨ w a = 2)
    (wb : w b = 2) (sep : a = b → a = L) :
    ∃ (K : ℕ) (g : ℕ → ℕ), Valid K M (fun i : Fin n => T i.succ) g ∧
      (Fits K M (fun i : Fin n => T i.succ) g → Fits L M T w) := by
  let g r := w r - (if r = a then 1 else 0) - (if r = b then 1 else 0)
  let K := if g L = 0 then L+1 else L
  have lim : L ≤ K ∧ K ≤ L+1 := by unfold K; split <;> omega
  have ma : a ∈ Icc L M := mem_Icc.mpr ⟨aa,by omega⟩
  have mb : b ∈ Icc L M := mem_Icc.mpr ⟨by omega,bb⟩
  have sub : Icc K M ⊆ Icc L M := fun r h => mem_Icc.mpr
    ⟨lim.1.trans (mem_Icc.mp h).1,(mem_Icc.mp h).2⟩
  have budget (f : ℕ → ℕ) :
      (∑ r ∈ Icc K M, g r * f r) + f a + f b = ∑ r ∈ Icc L M, w r * f r := by
    rw [sum_subset sub (f:=fun r => g r * f r) (by
      intro r hr h
      simp only [mem_Icc] at hr h
      have e : r = L := by omega
      subst r
      have z : g L = 0 := by by_contra ne; simp [K,ne] at h; omega
      simp [z])]
    have eq (r : ℕ) (h : r ∈ Icc L M) :
        w r * f r = g r * f r + (if r = a then f r else 0) + (if r = b then f r else 0) := by
      have := v.bounds r h
      have t : w r = g r + (if r = a then 1 else 0) + (if r = b then 1 else 0) := by
        unfold g
        split_ifs with ra rb
        · rw [rb,wb]
        · omega
        · omega
        · omega
      conv_lhs => rw [t,add_mul,add_mul]
      split_ifs <;> simp only [one_mul,zero_mul]
    rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos ma,if_pos mb]
  refine ⟨K,g,⟨fun i j lt => v.inc (Fin.succ_lt_succ_iff.mpr lt),?_,?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    have := v.bounds r (sub hr)
    have rl := (mem_Icc.mp hr).1
    by_cases e : r = L
    · subst r
      have : g L ≠ 0 := by intro h; simp [K,h] at rl
      unfold g at this ⊢
      omega
    by_cases ra : r = a
    · subst r
      have h := ok.resolve_left e
      have ne : a ≠ b := fun q => e (sep q)
      simp [g,h,ne]
    by_cases rb : r = b
    · subst r; simp [g,wb,ra]
    simpa [g,ra,rb]
  · have h := budget (fun _ => 1)
    simp only [mul_one,v.count] at h
    omega
  · have h := budget id
    have t := v.total
    rw [Fin.sum_univ_succ] at t
    simp only [id_eq] at h
    omega
  · intro u
    have h := rank_pair_delete_cuts n L M a b T v.inc aa ab bb first w
      (fun r hr => (v.bounds r hr).1) v.cuts u
    have p := budget (fun r => u-r)
    omega
  · intro r hr h i
    have z := v.bounds r (sub hr)
    have l : L+r ≤ T 0 := by
      by_cases e : r = a ∨ r = b
      · omega
      simp only [not_or] at e
      have wr : w r = 1 := by simpa [g,e.1,e.2] using h
      exact v.singles r (sub hr) wr 0
    have := v.inc (Fin.succ_pos i)
    omega
  · rintro ⟨A,B,ts,inv⟩
    refine ⟨Fin.cons a A,Fin.cons b B,?_,fun f => ?_⟩
    · intro i
      cases i using Fin.cases
      · simpa using first.symm
      · simpa using ts _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,inv]
    have := budget f
    omega
