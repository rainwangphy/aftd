import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1EdgeCouplingsFeasible
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileEdge
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1ProfileLottery
import AFTD.Kb.GameTheoryEconomics.RankingKendallTau
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery

/-!
# ordinal_ef1_disagreement_lower

Topic: fair_division   Node: 7b4e6fa4f049

Provenance: helper lemma. OP-4471, IN-2772. Helper for op_4471_simultaneous_recourse_tradeoff. A variant of the adjacent-swap test in the OP-4259 technique note of 2026-12-24, with two displaced labels controlling the inversion count.

For m and K at least four and h positive, every feasible two-ranking edge coupling budget r satisfies min(m,K) ≤ 4r.
-/

open Finset
set_option maxHeartbeats 800000

namespace OrdinalEF1Disagreement

variable {m q t h K : ℕ}

-- The order starts with 1,...,2q. Insert 4q-1 at rank t,
-- followed by 0 at rank 2q+1. Only the two insertions cause inversions.
def label (q t i : ℕ) : ℕ :=
  if i < t then i+1
  else if i = t then 4*q-1
  else if i ≤ 2*q then i
  else if i = 2*q+1 then 0
  else if i < 4*q then i-1
  else i

def rank (q t x : ℕ) : ℕ :=
  if x = 0 then 2*q+1
  else if x ≤ t then x-1
  else if x ≤ 2*q then x
  else if x < 4*q-1 then x+1
  else if x = 4*q-1 then t
  else x

def order (hq : 1 ≤ q) (hm : 4*q ≤ m) (ht : t ≤ 2*q) : Equiv.Perm (Fin m) where
  toFun i := ⟨label q t i.val, by unfold label; split_ifs <;> omega⟩
  invFun x := ⟨rank q t x.val, by unfold rank; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change rank q t (label q t i.val) = i.val
    by_cases hi : i.val < t
    · have h : i.val+1 ≤ t := hi
      simp [label, hi, rank, h]
    · unfold label
      split_ifs <;> unfold rank <;> split_ifs <;> omega
  right_inv x := by
    apply Fin.ext
    change label q t (rank q t x.val) = x.val
    unfold label rank
    split_ifs <;> omega

lemma kendall (hq : 1 ≤ q) (hm : 4*q ≤ m) (ht : t ≤ 2*q) (ht' : 2*q-1 ≤ t) :
    ranking_kendall_tau (Equiv.refl _) (order hq hm ht) ≤ 4*q := by
  let S := (univ : Finset (Fin m × Fin m)).filter
    (fun p => p.1 < p.2 ∧ (order hq hm ht).symm p.2 < (order hq hm ht).symm p.1)
  have inv (p : Fin m × Fin m) (hp : p ∈ S) :
      p.1.val < p.2.val ∧
      ((p.1.val = 0 ∧ (p.2.val ≤ 2*q ∨ p.2.val = 4*q-1)) ∨
       (2*q ≤ p.1.val ∧ p.2.val = 4*q-1)) := by
    obtain ⟨hx,hy⟩ := (mem_filter.mp hp).2
    change rank q t p.2.val < rank q t p.1.val at hy
    unfold rank at hy
    split_ifs at hy <;> omega
  change S.card ≤ 4*q
  let f := fun p : Fin m × Fin m =>
    if p.1.val = 0 then (if p.2.val = 4*q-1 then 0 else p.2.val) else p.1.val + 1
  refine le_trans (card_le_card_of_injOn (t := range (4*q)) f ?_ ?_) (by simp)
  · intro p hp
    have := inv p hp
    apply mem_range.mpr
    unfold f
    split_ifs <;> omega
  · intro p hp u hu e
    have hp' := inv p hp
    have hu' := inv u hu
    unfold f at e
    apply Prod.ext <;> apply Fin.ext <;> split_ifs at e <;> omega

lemma neighbors (hq : 1 ≤ q) (hm : 4*q ≤ m) (hh : 1 ≤ h) :
    ordinal_ef1_batch_neighbors h (order hq hm (le_refl (2*q)))
      (order hq hm (Nat.sub_le (2*q) 1)) := by
  let z : Fin m := ⟨4*q-1,by omega⟩
  have rel (x : Fin m) (hx : x ∉ ({z} : Finset (Fin m))) :
      (rank q (2*q) x.val = rank q (2*q-1) x.val ∧
       (rank q (2*q) x.val < 2*q-1 ∨ 2*q < rank q (2*q) x.val)) ∨
      (rank q (2*q) x.val = 2*q-1 ∧ rank q (2*q-1) x.val = 2*q) := by
    have hne : x.val ≠ 4*q-1 := fun e => hx (mem_singleton.mpr (Fin.ext e))
    unfold rank
    split_ifs <;> omega
  refine ⟨{z}, by simpa, ?_⟩
  intro x hx y hy
  change rank q (2*q) x.val < rank q (2*q) y.val ↔
    rank q (2*q-1) x.val < rank q (2*q-1) y.val
  have h₁ := rel x hx
  have h₂ := rel y hy
  omega

def atGood (a : Fin m → Fin 2) (i : ℕ) : Fin 2 :=
  if hi : i < m then a ⟨i,hi⟩ else 0

def Splits (q t : ℕ) (w : ℕ → Fin 2) : Prop :=
  (∀ i : ℕ, 2*i+1 < 4*q → w (2*i) ≠ w (2*i+1)) ∧
  (∀ i : ℕ, 2*i+1 < 4*q → w (label q t (2*i)) ≠ w (label q t (2*i+1)))

lemma splits_of_support (hq : 1 ≤ q) (hm : 4*q ≤ m) (ht : t ≤ 2*q)
    {p : (Fin m → Fin 2) → ℝ} (valid : ordinal_ef1_profile_lottery
      (Equiv.refl _) (order hq hm ht) p) {a : Fin m → Fin 2} (ha : 0 < p a) :
    Splits q t (atGood a) := by
  constructor
  · intro i hi
    rw [atGood, dif_pos (show 2*i < m by omega), atGood, dif_pos (show 2*i+1 < m by omega)]
    exact valid.1.2.2 a ha i (by omega)
  · intro i hi
    have hb (j : ℕ) (hj : j < m) : label q t j < m := by unfold label; split_ifs <;> omega
    rw [atGood, dif_pos (hb _ (by omega)), atGood, dif_pos (hb _ (by omega))]
    exact valid.2.2.2 a ha i (by omega)

-- The even positions inside each of the two halves have a common owner.
lemma half {w : ℕ → Fin 2} (h : Splits q t w) (ht : 2*q-1 ≤ t) (ht' : t ≤ 2*q)
    (j : ℕ) (hj : j = 0 ∨ j = q) (i : ℕ) (hi : i < q) :
    w (2*(j+i)) = w (2*j) := by
  have link (k : ℕ) (hk : k+1 < 2*q) (hne : k+1 ≠ q) :
      w (2*k) = w (2*(k+1)) := by
    have hx := h.1 k (by omega)
    have hy : w (2*k+1) ≠ w (2*(k+1)) := by
      rcases lt_or_gt_of_ne hne with hl | hr
      · have ht₁ := h.2 k (by omega)
        rw [show label q t (2*k) = 2*k+1 by unfold label; split_ifs <;> omega,
            show label q t (2*k+1) = 2*(k+1) by unfold label; split_ifs <;> omega] at ht₁
        exact ht₁
      · have ht₂ := h.2 (k+1) (by omega)
        rw [show label q t (2*(k+1)) = 2*k+1 by unfold label; split_ifs <;> omega,
            show label q t (2*(k+1)+1) = 2*(k+1) by unfold label; split_ifs <;> omega] at ht₂
        exact ht₂
    omega
  induction i with
  | zero => rfl
  | succ i ih => exact (link (j+i) (by omega) (by omega)).symm.trans (ih (by omega))

lemma across {w : ℕ → Fin 2} (hq : 1 ≤ q) (h : Splits q (2*q) w) :
    w (2*q) = w 0 := by
  have hx := h.1 (q-1) (by omega)
  have hy := h.2 (q-1) (by omega)
  rw [show label q (2*q) (2*(q-1)) = 2*(q-1)+1 by unfold label; split_ifs <;> omega,
      show label q (2*q) (2*(q-1)+1) = 2*q by unfold label; split_ifs <;> omega] at hy
  have hz := half h (by omega) le_rfl 0 (Or.inl rfl) (q-1) (by omega)
  simp only [zero_add,mul_zero] at hz
  omega

lemma opposite {w : ℕ → Fin 2} (hq : 1 ≤ q) (h : Splits q (2*q-1) w) :
    w (2*q) ≠ w 0 := by
  have hx := h.2 q (by omega)
  rw [show label q (2*q-1) (2*q) = 2*q by unfold label; split_ifs <;> omega,
      show label q (2*q-1) (2*q+1) = 0 by unfold label; split_ifs <;> omega] at hx
  exact hx

lemma far {a b : Fin m → Fin 2} (hq : 1 ≤ q) (hm : 4*q ≤ m)
    (ha : Splits q (2*q) (atGood a)) (hb : Splits q (2*q-1) (atGood b)) :
    2*q ≤ allocation_dist a b := by
  obtain ⟨j,hj,hne⟩ : ∃ j, (j = 0 ∨ j = q) ∧ atGood a (2*j) ≠ atGood b (2*j) := by
    by_cases hz : atGood a 0 = atGood b 0
    · exact ⟨q,Or.inr rfl,fun e => opposite hq hb (e.symm.trans ((across hq ha).trans hz))⟩
    · exact ⟨0,Or.inl rfl,hz⟩
  have diff (i : ℕ) (hi : i < q) : atGood a (2*(j+i)) ≠ atGood b (2*(j+i)) := by
    rw [half ha (by omega) le_rfl j hj i hi, half hb le_rfl (by omega) j hj i hi]
    exact hne
  let f := fun i : Fin (2*q) => (⟨2*j + i.val,by omega⟩ : Fin m)
  unfold allocation_dist hammingDist
  refine le_trans (show 2*q ≤ (univ : Finset (Fin (2*q))).card by simp)
    (card_le_card_of_injOn f ?_ ?_)
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hd : atGood a (2*j+i.val) ≠ atGood b (2*j+i.val) := by
      let k := i.val/2
      have he := diff k (by unfold k; omega)
      rcases (show 2*j+i.val = 2*(j+k) ∨ 2*j+i.val = 2*(j+k)+1 by unfold k; omega) with e|e
      · rw [e]
        exact he
      · rw [e]
        have hx := ha.1 (j+k) (by unfold k; omega)
        have hy := hb.1 (j+k) (by unfold k; omega)
        omega
    rw [atGood,dif_pos (by omega),atGood,dif_pos (by omega)] at hd
    exact hd
  · intro i _ j' _ e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e : 2*j + i.val = 2*j + j'.val))

lemma cost {r : ℝ}
    {μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ}
    (hq : 1 ≤ q) (hm : 4*q ≤ m) (hk : 4*q ≤ K) (hh : 1 ≤ h)
    (hc : ordinal_ef1_edge_couplings_feasible K h r μ) : ((2*q : ℕ) : ℝ) ≤ r := by
  let π := Equiv.refl (Fin m)
  let σ := order hq hm (le_refl (2*q))
  let τ := order hq hm (Nat.sub_le (2*q) 1)
  have hedge : ordinal_ef1_profile_edge K h π σ π τ :=
    ⟨(kendall hq hm (le_refl (2*q)) (by omega)).trans hk,
      (kendall hq hm (Nat.sub_le (2*q) 1) le_rfl).trans hk,
      ⟨∅, by simp, fun _ _ _ _ => Iff.rfl⟩, neighbors hq hm hh⟩
  obtain ⟨γ,pos,row,col,hcost⟩ := hc.2 π σ π τ hedge
  have total : ∑ a, ∑ b, γ a b = 1 := by
    simp only [row]
    exact (hc.1 π σ).1.1.2
  refine le_trans (b := ∑ a, ∑ b, γ a b * ((2*q : ℕ) : ℝ)) ?_
    (le_trans (sum_le_sum ?_) hcost)
  · simp only [←sum_mul, total,one_mul,le_refl]
  intro a _
  apply sum_le_sum
  intro b _
  rcases (pos a b).eq_or_lt with e|e
  · rw [←e,zero_mul,zero_mul]
  have pa : 0 < μ π σ a := by
    rw [←row]
    exact e.trans_le (single_le_sum (f:=γ a) (fun v _ => pos a v) (mem_univ b))
  have pb : 0 < μ π τ b := by
    rw [←col]
    exact e.trans_le (single_le_sum (f:=fun v => γ v b) (fun v _ => pos v b) (mem_univ a))
  have ha := splits_of_support hq hm (le_refl (2*q)) (hc.1 π σ) pa
  have hb := splits_of_support hq hm (Nat.sub_le (2*q) 1) (hc.1 π τ) pb
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast far hq hm ha hb) e.le

end OrdinalEF1Disagreement

theorem ordinal_ef1_disagreement_lower {m K h : ℕ} {r : ℝ}
    {μ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ}
    (hm : 4 ≤ m) (hk : 4 ≤ K) (hh : 1 ≤ h)
    (hc : ordinal_ef1_edge_couplings_feasible K h r μ) :
    min (m : ℝ) (K : ℝ) ≤ 4*r := by
  let q := min m K / 4
  have hq : 1 ≤ q := by unfold q; omega
  have hbound := OrdinalEF1Disagreement.cost hq (by unfold q; omega) (by unfold q; omega) hh hc
  have hs : min m K ≤ 4*(2*q) := by unfold q; omega
  exact le_trans (by exact_mod_cast hs : min (m : ℝ) (K : ℝ) ≤ 4*((2*q : ℕ) : ℝ))
    (mul_le_mul_of_nonneg_left hbound (by norm_num))
