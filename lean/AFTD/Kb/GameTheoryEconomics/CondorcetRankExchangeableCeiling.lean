import AFTD.Prelude

/-!
# condorcet_rank_exchangeable_ceiling

Topic: social_choice   Node: 1f0da1a5a62a

Provenance: original. Related work: OP-4157, IN-2651. Original obstruction to a proposed rank extension. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/redraw_tests.md.

There exists a sixteen-row table D of nested counts and natural weights satisfying RankSelect.Valid, including total weight 100 million, group sizes three and four and the endpoint product tests at .58 and .72. For every probability vector on the eighteen labels and every two arrays l,h indexed by labels and rows satisfying RankSelect.Feasible, the weighted credit RankSelect.Cost is at most 244800000. Feasibility requires nonnegative l,h with sum at most one pointwise, the weighted low intersection on rows with all three low at least .58^4 times the kept mass, and weighted high probability at most .28 times the kept mass. Credit is scaled by five times the total table weight, so the bound is .4896.
-/

open Finset
namespace RankSelect
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  w : ℕ

abbrev I := Fin 16
abbrev Label := Fin 6 × Fin 3
abbrev Table := I → Row
def witness : Table := ![
  ⟨3,3,4,4,2248496⟩,
  ⟨3,3,3,4,6893936⟩,
  ⟨3,3,2,4,5221424⟩,
  ⟨3,3,1,4,5147344⟩,
  ⟨2,3,4,4,6501724⟩,
  ⟨2,3,3,3,2319400⟩,
  ⟨2,3,1,3,6426200⟩,
  ⟨2,2,3,3,15740800⟩,
  ⟨2,2,2,2,13791620⟩,
  ⟨2,2,1,2,690240⟩,
  ⟨2,2,0,2,582692⟩,
  ⟨2,2,0,0,2153600⟩,
  ⟨1,2,2,2,19053848⟩,
  ⟨0,3,4,4,2566276⟩,
  ⟨0,0,3,3,7824680⟩,
  ⟨0,0,0,3,2837720⟩]

def Moment (D : Table) (x y : Row → ℕ) (t i j : ℕ) : Prop :=
  let l := 50^(i+j)*∑ r, (D r).w * (x (D r)).choose i * (y (D r)).choose j
  let u := 100000000*t^(i+j)*Nat.choose 3 i*Nat.choose 4 j
  u ≤ l ∧ (i+j=1 → u=l)
def Valid (D : Table) : Prop :=
  (∑ r, (D r).w)=100000000 ∧
  (∀ r, (D r).a ≤ (D r).b ∧ (D r).b ≤ 3 ∧ (D r).c ≤ (D r).d ∧ (D r).d ≤ 4) ∧
  ∀ i : Fin 4, ∀ j : Fin 5, Moment D Row.a Row.c 29 i j ∧ Moment D Row.b Row.d 36 i j

-- Conditional chance, in twelfths, that a uniform m-subset lies in a k-subset.
def sub (k m : ℕ) := (12 * k.choose m) / Nat.choose 4 m
def allLow (r : Row) (s : Label) :=
  if s.2.val=0 then sub r.c (s.1.val-1) else 0
def allMid (r : Row) (s : Label) :=
  if s.2.val≤1 then sub r.d (s.1.val-1) else 0
def highest (r : Row) (s : Label) :=
  if s.1.val=5 then 0 else
    sub (if s.2.val=0 then r.c else if s.2.val=1 then r.d else 4) s.1.val
def price (r : Row) (s : Label) :=
  s.1.val * (if r.a=3 then 12+allLow r s else allMid r s) + highest r s

def Cap (D : Table) (s : Label) : Prop :=
  50^4 * ∑ i, (D i).w*price (D i) s ≤
    12*100000000*(5*3060000 - s.1.val*(1750000-29^4))

lemma ok : Valid witness := by
  unfold Valid Moment
  decide +kernel
lemma prices : ∀ s, Cap witness s := by
  unfold Cap
  decide +kernel

noncomputable section
abbrev Rule := Label → I → ℝ

-- Low and high probabilities conditional on a kept reply. The upper bound
-- allows a win on any reply above the high cutoff or reaching the old maximum.
def credit (r : Row) (s : Label) (l h : ℝ) : ℝ :=
  s.1.val * min (h + (allMid r s:ℝ)/12) (1-l+(allLow r s:ℝ)/12)
    + (highest r s:ℝ)/12
def low (r : Row) (l : ℝ) : ℝ := if r.a=3 then l else 0
def avg (D : Table) (p : Label → ℝ) (f : Rule) : ℝ :=
  ∑ s, p s * ∑ i, (D i).w * f s i
def Cost (D : Table) (p : Label → ℝ) (l h : Rule) : ℝ :=
  avg D p (fun s i => credit (D i) s (l s i) (h s i))
def Feasible (D : Table) (p : Label → ℝ) (l h : Rule) :=
  (∀ s i, 0 ≤ l s i ∧ 0 ≤ h s i ∧ l s i + h s i ≤ 1) ∧
  avg D p (fun s _ => s.1.val * (29/50:ℝ)^4) ≤
    avg D p (fun s i => s.1.val * low (D i) (l s i)) ∧
  avg D p (fun s i => s.1.val * h s i) ≤
    avg D p (fun s _ => s.1.val * (14/50:ℝ))

lemma rowCharge (r : Row) (s : Label) (l h : ℝ) (hh : 0 ≤ h) :
    credit r s l h + s.1.val*low r l - s.1.val*h ≤ (price r s : ℝ)/12 := by
  have m := Nat.cast_nonneg (α:=ℝ) s.1.val
  unfold credit low price
  by_cases e : r.a=3
  · rw [if_pos e,if_pos e,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have q := mul_le_mul_of_nonneg_left
      (min_le_right (h+(allMid r s:ℝ)/12) (1-l+(allLow r s:ℝ)/12)) m
    linarith only [q,mul_nonneg m hh]
  rw [if_neg e,if_neg e,Nat.cast_add,Nat.cast_mul]
  have q := mul_le_mul_of_nonneg_left
    (min_le_left (h+(allMid r s:ℝ)/12) (1-l+(allLow r s:ℝ)/12)) m
  linarith only [q]

lemma bound (s : Label) :
    (∑ i, ((witness i).w:ℝ)*((price (witness i) s:ℝ)/12)) +
      (∑ i, ((witness i).w:ℝ)*(s.1.val*(14/50:ℝ))) -
      (∑ i, ((witness i).w:ℝ)*(s.1.val*(29/50:ℝ)^4)) ≤ 244800000 := by
  have e : (∑ i, ((witness i).w:ℝ))=100000000 := by exact_mod_cast ok.1
  have t : s.1.val*(1750000-29^4) ≤ 5*3060000 := by
    have hl : s.1.val ≤ 5 := Nat.le_of_lt_succ s.1.isLt
    norm_num
    omega
  have hs := prices s
  unfold Cap at hs
  have q := (Nat.cast_le (α:=ℝ)).mpr hs
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_sub t] at q
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub (show 29^4≤1750000 by decide)] at q
  simp only [← mul_div_assoc,← sum_div,← sum_mul,e]
  linarith only [q]

lemma byLabel (s : Label) (l h : I → ℝ) (hh : ∀ i, 0≤h i) :
    (∑ i, ((witness i).w:ℝ)*credit (witness i) s (l i) (h i)) +
    (∑ i, ((witness i).w:ℝ)*(s.1.val*low (witness i) (l i))) -
    (∑ i, ((witness i).w:ℝ)*(s.1.val*h i)) +
    (∑ i, ((witness i).w:ℝ)*(s.1.val*(14/50:ℝ))) -
    (∑ i, ((witness i).w:ℝ)*(s.1.val*(29/50:ℝ)^4)) ≤ 244800000 := by
  apply le_trans _ (bound s)
  refine sub_le_sub ?_ le_rfl
  refine add_le_add ?_ le_rfl
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add,← mul_sub]
  exact mul_le_mul_of_nonneg_left (rowCharge _ _ _ _ (hh i)) (by positivity)

lemma aggregate (p : Label → ℝ) (hp : ∀ s, 0 ≤ p s) (sum : ∑ s, p s=1)
    (l h : Rule) (f : Feasible witness p l h) : Cost witness p l h ≤ 244800000 := by
  have v := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left
    (byLabel s (l s) (h s) (fun i => (f.1 s i).2.1)) (hp s)
  simp only [mul_add,mul_sub,sum_sub_distrib,sum_add_distrib,← sum_mul,sum,one_mul] at v
  obtain ⟨_,a,b⟩ := f
  unfold Cost avg at *
  simp only [← sum_mul] at a b
  linarith only [v,a,b]
end
end RankSelect

theorem condorcet_rank_exchangeable_ceiling :
    ∃ D : RankSelect.Table, RankSelect.Valid D ∧
    ∀ p : RankSelect.Label → ℝ, (∀ s, 0 ≤ p s) → (∑ s, p s)=1 →
      ∀ l h : RankSelect.Rule, RankSelect.Feasible D p l h → RankSelect.Cost D p l h ≤ 244800000 := by
  exact ⟨RankSelect.witness,RankSelect.ok,RankSelect.aggregate⟩
