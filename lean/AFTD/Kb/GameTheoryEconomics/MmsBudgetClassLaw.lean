import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_budget_class_law

Topic: fair_division   Node: ffee11c75a7e

Provenance: helper lemma. OP-4106, IN-2760. For the cost bound see Lemma 2 of Constant-Factor MMS Allocations Exist for Subadditive Valuations (https://www.cs.toronto.edu/~nisarg/papers/subadditive-mms.pdf). Compare its §5 for retry lists with a protection bid. arXiv:2611.05073, Theorem 1.4, repeats class draws a fixed number of times. Here alternative draws at spent positions bound the probability of many adaptive replacements. See state/campaigns/subadditive_half_mms/retry.md. Finite grid version for a general cut predicate, without the extra expected cost conclusion. The induction is on the remaining budget.

For any monotone predicate on subsets of a finite set that wins on at least one side of every cut of a class C, and natural numbers b,L, there is a probability distribution on bids bounded by L+1 per good, costing at most b plus the size of the ground set on its support, such that b times the chance of losing in strict comparison to any fixed rival with bids bounded by L is at most the total rival bid on C.
-/

set_option maxHeartbeats 1300000
set_option maxRecDepth 2000
namespace MmsBudgetPlay
open Finset MmsBids
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]
variable (u : X → ℕ) (D : X → X → Prop)

omit [Fintype X] in
lemma weighted (sep : ∀ x y, D x y → ¬D y x)
    (s : Finset X) (p : X → ℝ) (p0 : ∀ x, 0 ≤ p x)
    (pos : ∃ x ∈ s, 0 < p x) :
    ∃ x ∈ s, ∑ y ∈ s, p y * ind (D x y) * (u x + (u y : ℝ)) ≤ ∑ y ∈ s, p y * u y := by
  let F (x y : X) := p x * (p y * ind (D x y) * (u x + (u y:ℝ)))
  let G (x y : X) := p x * (p y * u y)
  have pair (x y : X) : F x y + F y x ≤ G x y + G y x := by
    have v : ind (D x y) + ind (D y x) ≤ 1 := by
      by_cases h : D x y
      · simp [ind,h,sep x y h]
      by_cases e : D y x <;> simp [ind,h,e]
    have w := mul_le_mul_of_nonneg_left v (show 0 ≤ p x * p y * (u x + (u y : ℝ)) from
      mul_nonneg (mul_nonneg (p0 x) (p0 y)) (by positivity))
    unfold F G
    linarith only [w]
  have symm (f : X → X → ℝ) :
      (∑ x ∈ s, ∑ y ∈ s, (f x y + f y x)) = 2 * ∑ x ∈ s, ∑ y ∈ s, f x y := by
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun x y => f y x)]
    ring
  have both := sum_le_sum (s:=s) fun x _ => sum_le_sum (s:=s) fun y _ => pair x y
  rw [symm,symm] at both
  by_contra! bad
  obtain ⟨x,hx,hp⟩ := pos
  have lt : (∑ i ∈ s, ∑ y ∈ s, G i y) < ∑ i ∈ s, ∑ y ∈ s, F i y := by
    simp only [F,G, ← mul_sum]
    exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (bad i hi).le (p0 i))
      ⟨x,hx,mul_lt_mul_of_pos_left (bad x hx) hp⟩
  linarith

lemma response (sep : ∀ x y, D x y → ¬D y x)
    (empty : ∃ x, u x = 0 ∧ ∀ y, D x y → 0 < u y)
    (combine : ∀ x z, ∃ t, u t ≤ u x + u z ∧ ∀ y, D t y → D x y ∧ D z y)
    (b : ℕ) (q : X → ℝ) (q0 : ∀ x, 0 ≤ q x) :
    ∃ x, u x ≤ b ∧ (b:ℝ) * ∑ y, q y * ind (D x y) ≤ ∑ y, q y * u y := by
  induction b using Nat.strong_induction_on generalizing q with
  | h b ih =>
    let s := univ.filter fun y => 0 < u y ∧ u y < b
    have outside (x y) (no : y ∉ s) :
        (b:ℝ) * (q y * ind (D x y)) ≤ q y * u y ∨ u y = 0 := by
      by_cases z : u y = 0
      · exact .inr z
      have ge : b ≤ u y := by
        simp only [s,mem_filter,mem_univ,true_and] at no
        omega
      left
      by_cases e : D x y
      · rw [ind_true e,mul_one,mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ge) (q0 _)
      · simpa [ind,e] using mul_nonneg (q0 y) (Nat.cast_nonneg (α:=ℝ) (u y))
    obtain ⟨a,ua,base⟩ := empty
    by_cases ne : ∃ x ∈ s, 0 < q x
    swap
    · refine ⟨a,by omega,?_⟩
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ s
      · have h : q y = 0 := le_antisymm (le_of_not_gt fun a => ne ⟨y,hy,a⟩) (q0 y)
        simp [h]
      rcases outside a y hy with h|h
      · exact h
      have e : ¬D a y := fun k => (Nat.ne_of_gt (base y k)) h
      simp [ind,e,h]
    obtain ⟨x,hx,good⟩ := weighted u D sep s q q0 ne
    have ⟨xp,xb⟩ := (mem_filter.mp hx).2
    let p y := if y ∈ s then q y * ind (D x y) else 0
    have p0 (y) : 0 ≤ p y := by
      unfold p
      split
      · exact mul_nonneg (q0 _) (ind_nonneg _)
      · exact le_rfl
    obtain ⟨z,uz,ret⟩ := ih (b-u x) (by omega) p p0
    obtain ⟨w,uw,hw⟩ := combine x z
    obtain ⟨t,ut,ht⟩ := combine a w
    refine ⟨t,by omega,?_⟩
    have sub (y) (hy : y ∈ s) : q y * ind (D t y) ≤ p y * ind (D z y) := by
      by_cases f : D t y
      · obtain ⟨h1,h2⟩ := hw y (ht y f).2
        simp [p,hy,ind,f,h1,h2]
      · rw [show ind (D t y) = 0 by simp [ind,f],mul_zero]
        exact mul_nonneg (p0 _) (ind_nonneg _)
    have ret' : ((b:ℝ)-u x) * ∑ y ∈ s, q y * ind (D t y) ≤ ∑ y, p y * u y := by
      rw [Nat.cast_sub xb.le] at ret
      refine le_trans ?_ ret
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (by exact_mod_cast xb.le))
      exact (sum_le_sum fun y h => sub y h).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (p0 _) (ind_nonneg _))
    have h2 : ∑ y ∈ s, q y * ind (D t y) ≤ ∑ y ∈ s, q y * ind (D x y) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ind_le fun h => (hw y (ht y h).2).1) (q0 y)
    have eq : (∑ y, p y * u y) + u x * (∑ y ∈ s, q y * ind (D x y)) =
        ∑ y ∈ s, q y * ind (D x y) * (u x + (u y:ℝ)) := by
      simp only [p,ite_mul,zero_mul, ← sum_filter,filter_mem_eq_inter,univ_inter]
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    have core : (b:ℝ) * ∑ y ∈ s, q y * ind (D t y) ≤ ∑ y ∈ s, q y * u y := by
      linarith only [ret',eq,good,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (u x))]
    rw [← sum_add_sum_compl s, ← sum_add_sum_compl s (fun y => q y * u y), mul_add]
    refine add_le_add core ?_
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    rcases outside t y (mem_compl.mp hy) with h|h
    · exact h
    have e : ¬D t y := fun k => (Nat.ne_of_gt (base y (ht y k).1)) h
    simp [ind,e,h]

lemma strat (sep : ∀ x y, D x y → ¬D y x)
    (empty : ∃ x, u x = 0 ∧ ∀ y, D x y → 0 < u y)
    (combine : ∀ x z, ∃ t, u t ≤ u x + u z ∧ ∀ y, D t y → D x y ∧ D z y)
    (b : ℕ) :
    ∃ p : {x // u x ≤ b} → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      ∀ y, b * ∑ x, p x * ind (D x.1 y) ≤ u y := by
  classical
  have : Nonempty X := ⟨empty.choose⟩
  have : Nonempty {x // u x ≤ b} := ⟨⟨empty.choose,by rw [empty.choose_spec.1];omega⟩⟩
  let A (x : {x // u x ≤ b}) (y : X) : ℝ := u y - b * ind (D x.1 y)
  obtain ⟨p,q,v,p0,p1,q0,_,hp,hq⟩ := Minimax.minimax A
  obtain ⟨x,hx,win⟩ := response u D sep empty combine b q q0
  have v0 : 0 ≤ v := by
    refine le_trans ?_ (hq ⟨x,hx⟩)
    simp only [A,sub_mul, sum_sub_distrib]
    apply sub_nonneg.mpr
    simpa only [mul_comm, mul_left_comm, mul_assoc,mul_sum] using win
  refine ⟨p,p0,p1,fun y => ?_⟩
  have h := v0.trans (hp y)
  simp only [A,mul_sub,sum_sub_distrib,← sum_mul,p1,one_mul] at h
  rw [mul_sum]
  exact (sum_congr rfl fun x _ => mul_left_comm (b:ℝ) (p x) (ind (D x.1 y))).le.trans (sub_nonneg.mp h)

end
end MmsBudgetPlay

namespace MmsBudgetPlay
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {d n L : ℕ}

def price (C : Finset α) (x : α → Fin (L+1)) : ℕ := ∑ e ∈ C, (x e : ℕ)

def fail (W : Finset α → Prop) (C : Finset α) (x y : α → Fin (L+1)) : Prop :=
    ¬W (C.filter fun e => y e ≤ x e)

lemma class_mixture (L b : ℕ) (W : Finset α → Prop) (C : Finset α)
    (mono : ∀ S T, S ⊆ T → W S → W T) (cut : ∀ S, W (C ∩ S) ∨ W (C \ S)) :
    ∃ p : {x : α → Fin (L+1) // price C x ≤ b} → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      ∀ y, b * ∑ x, p x * ind (fail W C x.1 y) ≤ price C y := by
  apply strat (price C) (fail W C) _ _ _ b
  · intro x y f g
    rcases cut (C.filter fun e => y e ≤ x e) with h|h
    · exact f (mono _ _ inter_subset_right h)
    refine g (mono _ _ ?_ h)
    intro e he
    obtain ⟨a,z⟩ := mem_sdiff.mp he
    exact mem_filter.mpr ⟨a,le_of_not_ge fun h => z (mem_filter.mpr ⟨a,h⟩)⟩
  · refine ⟨0,by simp [price],fun y hy => ?_⟩
    by_contra! h
    have win : W C := (cut C).elim (mono _ _ inter_subset_left) (mono _ _ sdiff_subset)
    refine hy (mono _ _ ?_ win)
    intro e he
    have a := single_le_sum (f:=fun e => (y e : ℕ)) (fun _ _ => Nat.zero_le _) he
    exact mem_filter.mpr ⟨he,Fin.le_def.mpr (a.trans h)⟩
  · intro x z
    refine ⟨fun e => max (x e) (z e),?_,fun y hy => ?_⟩
    · unfold price
      rw [← sum_add_distrib]
      refine sum_le_sum fun e _ => ?_
      rcases le_total (x e) (z e) with h|h <;> simp [h]
    · constructor
      · intro h
        refine hy (mono _ _ ?_ h)
        intro e he
        obtain ⟨a,t⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨a,t.trans (le_max_left _ _)⟩
      · intro h
        refine hy (mono _ _ ?_ h)
        intro e he
        obtain ⟨a,t⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨a,t.trans (le_max_right _ _)⟩

def mask (C : Finset α) (x : α → Fin (L+1)) (e : α) : Fin (L+2) :=
  if e ∈ C then (x e).succ else 0

lemma cost_mask (C : Finset α) (x : α → Fin (L+1)) :
    cost (mask C x) = price C x + (C.card:ℝ) := by
  unfold cost mask price
  simp only [apply_ite Fin.val,Fin.val_succ,Fin.val_zero,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_add, Nat.cast_one, ← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_add_distrib,Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one]
end
end MmsBudgetPlay

open Finset MmsBids MmsBudgetPlay in
theorem mms_budget_class_law {α : Type} [Fintype α] [DecidableEq α]  (L b : ℕ) (W : Finset α → Prop) (C : Finset α)
    (mono : ∀ S T, S ⊆ T → W S → W T) (cut : ∀ S, W (C ∩ S) ∨ W (C \ S)) :
    ∃ p : (α → Fin (L+2)) → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      (∀ x, p x ≠ 0 → cost x ≤ b + (Fintype.card α:ℝ)) ∧
      ∀ y : α → Fin (L+1), b * ∑ x, p x * ind (¬W (univ.filter fun e => (y e:ℕ) < x e)) ≤ price C y := by
  obtain ⟨p,p0,p1,hp⟩ := class_mixture L b W C mono cut
  let Y := {x : α → Fin (L+1) // price C x ≤ b}
  let q (z : α → Fin (L+2)) := ∑ x : Y, if mask C x.val = z then p x else 0
  have moment (g : (α → Fin (L+2)) → ℝ) :
      ∑ z, q z * g z = ∑ x : Y, p x * g (mask C x.val) := by
    simp only [q,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp [ite_mul]
  refine ⟨q, fun z => sum_nonneg fun x _ => ?_, ?_, ?_, ?_⟩
  · split <;> first | exact p0 _ | exact le_rfl
  · exact (show ∑ z, q z = ∑ x, p x by simpa using moment (fun _ => 1)).trans p1
  · intro z hz
    by_contra! h
    apply hz
    refine sum_eq_zero fun x _ => if_neg ?_
    intro eq
    subst z
    rw [cost_mask] at h
    exact not_le.mpr h (add_le_add (by exact_mod_cast x.property)
      (by exact_mod_cast card_le_univ C))
  · intro y
    rw [moment]
    refine le_trans ?_ (hp y)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ind_le ?_) (p0 _)
    intro bad win
    refine bad (mono _ _ ?_ win)
    intro e he
    obtain ⟨a,t⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mask,if_pos a,Fin.val_succ]
    exact Nat.lt_succ_of_le t
