import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ApproxMinimax
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.ZeroSumGame
import AFTD.Kb.GameTheoryEconomics.MixedStrategy
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.PureVsPayoff
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.PayoffVsPure

/-!
# mms_quadratic_class_packing

Topic: fair_division   Node: cc539c867c74

Provenance: helper lemma. OP-4106, IN-2739. The bidding comparison is Claims 3.1-3.3 of arXiv:2612.31277, whose Lemma 3.1 with k = n+1 already implies this bound informally. Here a small cost per bid replaces the budget constraints. See state/campaigns/subadditive_half_mms/surplus.md.

Take a finite type of goods and n agents, each with d pairwise disjoint finite classes of goods, where n(n-1) < d in natural numbers. Each agent i has a monotone winning predicate W i on finite sets of goods, and for every class of the agent and every set S, the part of the class inside S or the part outside S wins for that agent. Then there are pairwise disjoint sets of goods, one per agent, each winning for its agent.
-/

namespace MmsBids
open Finset

lemma minimax {X Y : Type} [Fintype X] [Fintype Y] [Nontrivial X] [Nonempty Y]
    (A : X → Y → ℝ) (v ε : ℝ) (he : 0 < ε)
    (h : ∀ q : Y → ℝ, (∀ y, 0 ≤ q y) → ∑ y, q y = 1 → ∃ x, ∑ y, A x y * q y ≤ v) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ ∀ y, ∑ x, p x * A x y ≤ v + ε := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x y, |A x y| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun z : X × Y => |A z.1 z.2|).bddAbove
    exact ⟨B, fun x y => hB ⟨(x, y), rfl⟩⟩
  let D : ℝ := |B| + 1
  have hD : 0 < D := by positivity
  have hb (x y) : -D ≤ A x y ∧ A x y ≤ D := by
    have := abs_le.mp ((hB x y).trans (le_abs_self B))
    constructor <;> simp only [D] <;> linarith [this.1, this.2]
  let a := Fintype.equivFin X
  let b := Fintype.equivFin Y
  have : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
  have : NeZero (Fintype.card Y) := ⟨Fintype.card_ne_zero⟩
  let G : ZeroSumGame (Fintype.card X) (Fintype.card Y) :=
    { payoff := fun i j => (D - A (a.symm i) (b.symm j)) / (2 * D)
      payoff_nonneg := fun i j => div_nonneg (by linarith [(hb (a.symm i) (b.symm j)).2]) (by positivity)
      payoff_le_one := fun i j => by
        rw [div_le_one (by positivity)]
        linarith [(hb (a.symm i) (b.symm j)).1] }
  obtain ⟨p, q, hpq⟩ := approx_minimax G Fintype.one_lt_card (ε / (2 * D)) (by positivity)
  obtain ⟨x, hx⟩ := h (fun y => q.weights (b y)) (fun y => q.nonneg _) (by
    rw [Equiv.sum_comp b q.weights]; exact q.sum_one)
  have psum : ∑ x, p.weights (a x) = 1 := by rw [Equiv.sum_comp a p.weights]; exact p.sum_one
  have qsum : ∑ y, q.weights (b y) = 1 := by rw [Equiv.sum_comp b q.weights]; exact q.sum_one
  refine ⟨fun x => p.weights (a x), fun x => p.nonneg _, psum, fun y => ?_⟩
  have key := hpq (a x) (b y)
  unfold payoffVsPure pureVsPayoff at key
  rw [← Equiv.sum_comp a, ← Equiv.sum_comp b] at key
  simp only [G, Equiv.symm_apply_apply] at key
  have e1 : ∑ i, p.weights (a i) * ((D - A i y) / (2 * D)) =
      (D - ∑ i, p.weights (a i) * A i y) / (2 * D) := by
    have t : D = ∑ i, p.weights (a i) * D := by rw [← sum_mul, psum, one_mul]
    conv_rhs => rw [show D - ∑ i, p.weights (a i) * A i y =
      ∑ i, p.weights (a i) * D - ∑ i, p.weights (a i) * A i y by rw [← t]]
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ j, (D - A x j) / (2 * D) * q.weights (b j) =
      (D - ∑ j, A x j * q.weights (b j)) / (2 * D) := by
    have t : D = ∑ j, q.weights (b j) * D := by rw [← sum_mul, qsum, one_mul]
    conv_rhs => rw [show D - ∑ j, A x j * q.weights (b j) =
      ∑ j, q.weights (b j) * D - ∑ j, A x j * q.weights (b j) by rw [← t]]
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, ← add_div, ge_iff_le, div_le_div_iff_of_pos_right (by positivity)] at key
  linarith

section product
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

lemma mass (p : ι → X → ℝ) (h : ∀ i, ∑ x, p i x = 1) : ∑ x : ι → X, ∏ i, p i (x i) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [h]

lemma resample (p : ι → X → ℝ) (h0 : ∀ i x, 0 ≤ p i x) (h : ∀ i, ∑ x, p i x = 1) (i : ι)
    (g : (ι → X) → ℝ) (v : ℝ) (hv : ∀ x, ∑ a, p i a * g (Function.update x i a) ≤ v) :
    ∑ x : ι → X, (∏ j, p j (x j)) * g x ≤ v := by
  classical
  let e : (ι → X) × X → (ι → X) × X := fun z => (Function.update z.1 i z.2, z.1 i)
  have he : Function.Involutive e := by
    rintro ⟨x, a⟩
    simp [e]
  have wt (x : ι → X) (a : X) : (∏ j, p j (Function.update x i a j)) * p i (x i) =
      (∏ j, p j (x j)) * p i a := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => p j (x j)) (mem_univ i)]
    have : ∏ j ∈ univ.erase i, p j (Function.update x i a j) = ∏ j ∈ univ.erase i, p j (x j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [this, Function.update_self]; ring
  have one : ∑ x : ι → X, (∏ j, p j (x j)) * g x =
      ∑ z : (ι → X) × X, (∏ j, p j (z.1 j)) * p i z.2 * g z.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only
    rw [← sum_mul, ← mul_sum, h, mul_one]
  have two : ∑ z : (ι → X) × X, (∏ j, p j (z.1 j)) * p i z.2 * g z.1 =
      ∑ z : (ι → X) × X, (∏ j, p j (z.1 j)) * p i z.2 * g (Function.update z.1 i z.2) := by
    rw [← Equiv.sum_comp he.toPerm]
    refine sum_congr rfl fun z _ => ?_
    change (∏ j, p j (Function.update z.1 i z.2 j)) * p i (z.1 i) * g (Function.update z.1 i z.2) = _
    rw [wt]
  rw [one, two, Fintype.sum_prod_type]
  calc _ = ∑ x : ι → X, (∏ j, p j (x j)) * ∑ a, p i a * g (Function.update x i a) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
    _ ≤ ∑ x : ι → X, (∏ j, p j (x j)) * v :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hv x) (prod_nonneg fun j _ => h0 _ _)
    _ = v := by rw [← sum_mul, mass p h, one_mul]

lemma pick (p : ι → X → ℝ) (h0 : ∀ i x, 0 ≤ p i x) (h : ∀ i, ∑ x, p i x = 1)
    (g : (ι → X) → ℝ) (v : ℝ) (hv : ∑ x : ι → X, (∏ j, p j (x j)) * g x ≤ v) : ∃ x, g x ≤ v := by
  by_contra! no
  have m := mass p h
  have : ∑ x : ι → X, (∏ j, p j (x j)) * v < ∑ x : ι → X, (∏ j, p j (x j)) * g x := by
    obtain ⟨x, hx⟩ : ∃ x : ι → X, 0 < ∏ j, p j (x j) := by
      by_contra! z
      have := sum_nonpos (s := univ) fun x _ => z x
      linarith
    exact sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (no x).le (prod_nonneg fun j _ => h0 _ _))
      ⟨x, mem_univ _, mul_lt_mul_of_pos_left (no x) hx⟩
  rw [← sum_mul, m, one_mul] at this
  linarith
end product

noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0
lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases p : P
  · simp [ind, p, h p]
  · simp only [ind, p, if_false]; split_ifs <;> norm_num
lemma ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]

variable {α : Type} [DecidableEq α] [Fintype α] {d L r : ℕ}

def cost {N : ℕ} (x : α → Fin N) : ℝ := ∑ e, ((x e : ℕ) : ℝ)
lemma cost_nonneg {N : ℕ} (x : α → Fin N) : 0 ≤ cost x := sum_nonneg fun _ _ => Nat.cast_nonneg _

noncomputable def pay (W : Finset α → Prop) (l κ : ℝ) (x : α → Fin (L+2)) (y : α → Fin (L+1)) : ℝ :=
  ind (¬ W (univ.filter fun e => (y e : ℕ) < x e)) + l * cost x - l * κ * cost y

def lost (C : Finset α) (z : Fin (r+1) → α → Fin (L+1)) (j : Fin (r+1)) : Finset α :=
  C.filter fun e => ∀ i, i ≠ j → z i e < z j e

def bid (C : Finset α) (z : Fin (r+1) → α → Fin (L+1)) (e : α) : Fin (L+2) :=
  if e ∈ C then ⟨(univ.sup fun j : Fin r => (z j.succ e : ℕ)) + 1, by
    have : (univ.sup fun j : Fin r => (z j.succ e : ℕ)) ≤ L :=
      Finset.sup_le fun j _ => by have := (z j.succ e).2; omega
    omega⟩ else 0

lemma one_lost {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T) {C : Finset α}
    (cut : ∀ S, W (C ∩ S) ∨ W (C \ S)) (z : Fin (r+1) → α → Fin (L+1)) :
    ∑ j, ind (¬ W (C \ lost C z j)) ≤ 1 := by
  classical
  by_cases h : ∃ j, ¬ W (C \ lost C z j)
  · obtain ⟨j, hj⟩ := h
    rw [sum_eq_single j]
    · unfold ind; split_ifs <;> norm_num
    · intro i _ ne
      have : W (C \ lost C z i) := by
        rcases cut (lost C z j) with a | a
        · refine mono _ _ ?_ a
          intro e he
          have h1 := (mem_filter.mp (mem_inter.mp he).2)
          refine mem_sdiff.mpr ⟨h1.1, fun h2 => ?_⟩
          have h2 := (mem_filter.mp h2)
          exact absurd (h1.2 i ne) (not_lt.mpr (h2.2 j ne.symm).le)
        · exact (hj a).elim
      simp [ind, this]
    · simp
  · push Not at h
    simp [ind, h]

lemma fail_lost {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T) (C : Finset α)
    (z : Fin (r+1) → α → Fin (L+1)) :
    ¬ W (univ.filter fun e => (z 0 e : ℕ) < bid C z e) → ¬ W (C \ lost C z 0) := by
  refine fun h g => h (mono _ _ ?_ g)
  intro e he
  obtain ⟨hc, hl⟩ := mem_sdiff.mp he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra no
  apply hl
  refine mem_filter.mpr ⟨hc, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
  have : (z j.succ e : ℕ) ≤ univ.sup fun j : Fin r => (z j.succ e : ℕ) :=
    le_sup (f := fun j : Fin r => (z j.succ e : ℕ)) (mem_univ j)
  simp only [bid, hc, if_true, not_lt] at no
  exact Fin.lt_def.mpr (by omega)

lemma cost_bids {C : Fin d → Finset α} (hC : Pairwise fun j k => Disjoint (C j) (C k))
    (z : Fin (r+1) → α → Fin (L+1)) :
    ∑ b, cost (bid (C b) z) ≤ Fintype.card α + ∑ j : Fin r, cost (z j.succ) := by
  classical
  unfold cost
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin r)))]
  have : (Fintype.card α : ℝ) = ∑ _e : α, (1:ℝ) := by simp
  rw [this, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hs : (((univ.sup fun j : Fin r => (z j.succ e : ℕ)) + 1 : ℕ) : ℝ) ≤
      1 + ∑ j : Fin r, ((z j.succ e : ℕ) : ℝ) := by
    have : (univ.sup fun j : Fin r => (z j.succ e : ℕ)) ≤ ∑ j : Fin r, (z j.succ e : ℕ) :=
      Finset.sup_le fun j _ => single_le_sum (f := fun j : Fin r => (z j.succ e : ℕ))
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 : (((univ.sup fun j : Fin r => (z j.succ e : ℕ)) : ℕ) : ℝ) ≤
      ((∑ j : Fin r, (z j.succ e : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2 ⊢
    linarith
  by_cases h : ∃ b, e ∈ C b
  · obtain ⟨b, hb⟩ := h
    rw [sum_eq_single b]
    · simpa [bid, hb] using hs
    · intro c _ ne
      have : e ∉ C c := fun hc => disjoint_left.mp (hC ne) hc hb
      simp [bid, this]
    · simp
  · push Not at h
    simp only [bid, h, if_false]
    simp only [Fin.val_zero, Nat.cast_zero, sum_const_zero]
    positivity

lemma relabel (q : (α → Fin (L+1)) → ℝ) (g : (Fin (r+1) → α → Fin (L+1)) → ℝ)
    (σ : Equiv.Perm (Fin (r+1))) :
    ∑ z : Fin (r+1) → α → Fin (L+1), (∏ j, q (z j)) * g (z ∘ σ) =
      ∑ z : Fin (r+1) → α → Fin (L+1), (∏ j, q (z j)) * g z := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl _)) fun z : Fin (r+1) → α → Fin (L+1) =>
    (∏ j, q (z j)) * g z]
  refine sum_congr rfl fun z _ => ?_
  have : (Equiv.arrowCongr σ.symm (Equiv.refl _)) z = z ∘ σ := by ext; simp [Equiv.arrowCongr]
  rw [this]
  congr 1
  exact (Equiv.prod_comp σ fun j => q (z j)).symm

lemma lost_swap (C : Finset α) (z : Fin (r+1) → α → Fin (L+1)) (σ : Equiv.Perm (Fin (r+1))) (j) :
    lost C (z ∘ σ) j = lost C z (σ j) := by
  ext e
  simp only [lost, mem_filter, Function.comp]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i hi => h _ (σ.injective.ne hi)⟩
  have := h (σ.symm i) (fun e => hi (by rw [← e]; simp))
  simpa using this

lemma respond {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T) {C : Fin d → Finset α}
    (hC : Pairwise fun j k => Disjoint (C j) (C k)) (cut : ∀ b S, W (C b ∩ S) ∨ W (C b \ S))
    (hd : 0 < d) (l : ℝ) (hl : 0 ≤ l) (q : (α → Fin (L+1)) → ℝ) (q0 : ∀ y, 0 ≤ q y)
    (q1 : ∑ y, q y = 1) :
    ∃ x : α → Fin (L+2), ∑ y, pay W l (r / d) x y * q y ≤ 1 / (r+1) + l * Fintype.card α / d := by
  classical
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  let w : (Fin (r+1) → α → Fin (L+1)) → ℝ := fun z => ∏ j, q (z j)
  have w0 (z) : 0 ≤ w z := prod_nonneg fun _ _ => q0 _
  have w1 : ∑ z, w z = 1 := mass (fun _ => q) fun _ => q1
  have fails (b : Fin d) : ∑ z, w z * ind (¬ W (C b \ lost (C b) z 0)) ≤ 1 / (r+1) := by
    have same (j : Fin (r+1)) : ∑ z, w z * ind (¬ W (C b \ lost (C b) z j)) =
        ∑ z, w z * ind (¬ W (C b \ lost (C b) z 0)) := by
      rw [← relabel q (fun z => ind (¬ W (C b \ lost (C b) z 0))) (Equiv.swap 0 j)]
      refine sum_congr rfl fun z _ => ?_
      rw [lost_swap, Equiv.swap_apply_left]
    have tot : ∑ j : Fin (r+1), ∑ z, w z * ind (¬ W (C b \ lost (C b) z j)) ≤ 1 := by
      rw [sum_comm, ← w1]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (w0 z) (one_lost mono (cut b) z)
    rw [sum_congr rfl fun j _ => same j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
    rw [le_div_iff₀ (by positivity)]
    push_cast at tot
    linarith
  have costs (j : Fin (r+1)) : ∑ z, w z * cost (z j) = ∑ z, w z * cost (z 0) := by
    rw [← relabel q (fun z => cost (z 0)) (Equiv.swap 0 j)]
    refine sum_congr rfl fun z _ => ?_
    simp only [w, Function.comp, Equiv.swap_apply_left]
  by_contra! no
  have split (b : Fin d) : ∑ z, w z * pay W l (r/d) (bid (C b) z) (z 0) =
      ∑ ys : Fin r → α → Fin (L+1), (∏ j, q (ys j)) *
        ∑ y, pay W l (r/d) (bid (C b) (Fin.cons y ys : Fin (r+1) → α → Fin (L+1))) y * q y := by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => α → Fin (L+1)), Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun ys _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [w, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have indep (b : Fin d) (ys : Fin r → α → Fin (L+1)) (y y') :
      bid (C b) (Fin.cons y ys : Fin (r+1) → α → Fin (L+1)) =
      bid (C b) (Fin.cons y' ys : Fin (r+1) → α → Fin (L+1)) := by
    funext e; simp [bid]
  have low (b : Fin d) : 1 / (r+1) + l * Fintype.card α / d <
      ∑ z, w z * pay W l (r/d) (bid (C b) z) (z 0) := by
    rw [split]
    by_contra! hh
    obtain ⟨ys, hy⟩ := pick (fun _ : Fin r => q) (fun _ => q0) (fun _ => q1) _ _ hh
    have := no (bid (C b) (Fin.cons (fun _ => 0) ys : Fin (r+1) → α → Fin (L+1)))
    refine absurd hy (not_le.mpr (this.trans_le (le_of_eq ?_)))
    exact sum_congr rfl fun y _ => by rw [indep b ys (fun _ => 0) y]
  have sumlow : (d:ℝ) * (1 / (r+1) + l * Fintype.card α / d) <
      ∑ b : Fin d, ∑ z, w z * pay W l (r/d) (bid (C b) z) (z 0) := by
    have := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin d))) ⟨⟨0, hd⟩, mem_univ _⟩ fun b _ => low b
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have high : ∑ b : Fin d, ∑ z, w z * pay W l (r/d) (bid (C b) z) (z 0) ≤
      d * (1 / (r+1)) + (l * (Fintype.card α + r * ∑ z, w z * cost (z 0)) -
        l * r * ∑ z, w z * cost (z 0)) := by
    have a1 : ∑ b : Fin d, ∑ z, w z * pay W l (r/d) (bid (C b) z) (z 0) ≤
        ∑ b : Fin d, ∑ z, w z * ind (¬ W (C b \ lost (C b) z 0)) +
        (l * ∑ z, w z * ∑ b, cost (bid (C b) z) - l * r * ∑ z, w z * cost (z 0)) := by
      have : l * r * ∑ z, w z * cost (z 0) = ∑ _b : Fin d, ∑ z, w z * (l * (r/d) * cost (z 0)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        field_simp
      rw [this]
      have : l * ∑ z, w z * ∑ b, cost (bid (C b) z) = ∑ b : Fin d, ∑ z, w z * (l * cost (bid (C b) z)) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun b _ => by ring
      rw [this, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      have := mul_le_mul_of_nonneg_left (ind_le (fail_lost mono (C b) z)) (w0 z)
      unfold pay
      nlinarith [this]
    refine a1.trans (add_le_add ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ hl) _))
    · refine (sum_le_sum fun b _ => fails b).trans (le_of_eq ?_)
      simp
    · calc _ ≤ ∑ z, w z * (Fintype.card α + ∑ j : Fin r, cost (z j.succ)) :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cost_bids hC z) (w0 z)
        _ = _ := by
            simp only [mul_add, sum_add_distrib, mul_sum]
            rw [← sum_mul, w1, one_mul, sum_comm]
            congr 1
            rw [sum_congr rfl fun j _ => costs (Fin.succ j)]
            simp [mul_sum]
  have : (d:ℝ) * (1 / (r+1) + l * Fintype.card α / d) = d * (1/(r+1)) + l * Fintype.card α := by
    field_simp
  rw [this] at sumlow
  nlinarith [sumlow, high]

def rival {n : ℕ} (x : Fin n → α → Fin (L+2)) (i : Fin n) (e : α) : Fin (L+1) :=
  ⟨min L ((univ.erase i).sup fun j => (x j e : ℕ)), by omega⟩

lemma cost_rival {n : ℕ} (x : Fin n → α → Fin (L+2)) (i : Fin n) :
    cost (rival x i) ≤ ∑ j ∈ univ.erase i, cost (x j) := by
  unfold cost
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  have : min L ((univ.erase i).sup fun j => (x j e : ℕ)) ≤ ∑ j ∈ univ.erase i, (x j e : ℕ) :=
    (min_le_right _ _).trans (Finset.sup_le fun j hj =>
      single_le_sum (f := fun j => (x j e : ℕ)) (fun _ _ => Nat.zero_le _) hj)
  exact_mod_cast this

def share {n : ℕ} (x : Fin n → α → Fin (L+2)) (i : Fin n) : Finset α :=
  univ.filter fun e => ∀ j, j ≠ i → x j e < x i e

lemma fail_share {n : ℕ} {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T)
    (x : Fin n → α → Fin (L+2)) (i : Fin n) :
    ind (¬ W (share x i)) ≤ ind (¬ W (univ.filter fun e => (rival x i e : ℕ) < x i e)) +
      (∑ j ∈ univ.erase i, cost (x j)) / (L+1) := by
  have nn : 0 ≤ (∑ j ∈ univ.erase i, cost (x j)) / ((L:ℝ)+1) :=
    div_nonneg (sum_nonneg fun _ _ => cost_nonneg _) (by positivity)
  by_cases h : ∃ j ∈ univ.erase i, ∃ e, L < (x j e : ℕ)
  · obtain ⟨j, hj, e, he⟩ := h
    have h1 : ((L:ℝ)+1) ≤ ∑ j ∈ univ.erase i, cost (x j) := by
      have a : ((x j e : ℕ):ℝ) ≤ cost (x j) :=
        single_le_sum (f := fun e => ((x j e : ℕ):ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ e)
      have b := single_le_sum (f := fun j => cost (x j)) (fun _ _ => cost_nonneg _) hj
      have c : ((L:ℝ)+1) ≤ ((x j e : ℕ):ℝ) := by exact_mod_cast he
      exact c.trans (a.trans b)
    have h2 : 1 ≤ (∑ j ∈ univ.erase i, cost (x j)) / ((L:ℝ)+1) := by
      rwa [le_div_iff₀ (by positivity), one_mul]
    have h3 : ind (¬ W (share x i)) ≤ 1 := by unfold ind; split_ifs <;> norm_num
    linarith [ind_nonneg (¬ W (univ.filter fun e => (rival x i e : ℕ) < x i e))]
  · push Not at h
    refine le_add_of_le_of_nonneg (ind_le fun a b => a (mono _ _ ?_ b)) nn
    intro e he
    have he := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    have hj := mem_erase.mpr ⟨hj, mem_univ j⟩
    have a := le_sup (f := fun j => (x j e : ℕ)) hj
    have b : (univ.erase i).sup (fun j => (x j e : ℕ)) ≤ L := Finset.sup_le fun j hj => h j hj e
    simp only [rival, min_eq_right b] at he
    exact Fin.lt_def.mpr (lt_of_le_of_lt a he)

lemma rival_update {n : ℕ} (x : Fin n → α → Fin (L+2)) (i : Fin n) (a) :
    rival (Function.update x i a) i = rival x i := by
  funext e
  simp only [rival]
  congr 2
  exact Finset.sup_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
end MmsBids

theorem mms_quadratic_class_packing {α : Type} [DecidableEq α] [Fintype α] {n d : ℕ}
    (hd : n * (n-1) < d) {W : Fin n → Finset α → Prop} {C : Fin n → Fin d → Finset α}
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) (h : mms_cut_blocks W C) :
    ∃ S : Fin n → Finset α, (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j) := open MmsBids Finset in by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0⟩
  have d0 : 0 < d := by omega
  by_cases ne : Nonempty α
  swap
  · rw [not_nonempty_iff] at ne
    refine ⟨fun _ => ∅, fun i => ?_, fun _ _ _ => disjoint_empty_left _⟩
    rcases (h i).2 ⟨0, d0⟩ ∅ with a | a <;> exact mono i _ _ (fun e => (ne.false e).elim) a
  set m : ℝ := (Fintype.card α : ℝ)
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have dr : (0:ℝ) < d := by exact_mod_cast d0
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast d0
  have gap : (n:ℝ) * (n-1) < d := by
    have : ((n * (n-1) : ℕ):ℝ) < d := by exact_mod_cast hd
    rwa [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at this
  let l : ℝ := 1 / (4 * n * (n+1) * (m+1))
  have l0 : 0 < l := by positivity
  let s : ℝ := l * (1 - n * (n-1) / d)
  have s0 : 0 < s := mul_pos l0 (by rw [sub_pos, div_lt_one dr]; exact gap)
  obtain ⟨L, hL⟩ := exists_nat_gt ((n:ℝ) / s)
  have hL' : ((n:ℝ)-1) / (L+1) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ s0] at hL
    nlinarith
  let v : ℝ := 1 / (n+1) + l * m / d
  let ε : ℝ := 1 / (4 * n * (n+1))
  have e0 : 0 < ε := by positivity
  have str (i : Fin n) := minimax (X := α → Fin (L+2)) (Y := α → Fin (L+1))
    (pay (W i) l (n/d)) v ε e0
    (fun q q0 q1 => respond (r := n) (mono i) (h i).1 (h i).2 d0 l l0.le q q0 q1)
  choose p p0 p1 hp using str
  have each (i : Fin n) : ∑ x : Fin n → α → Fin (L+2), (∏ j, p j (x j)) *
      pay (W i) l (n/d) (x i) (rival x i) ≤ v + ε := by
    refine resample p p0 p1 i (fun x => pay (W i) l (n/d) (x i) (rival x i)) _ fun x => ?_
    simp only [rival_update, Function.update_self]
    exact hp i _
  obtain ⟨x, hx⟩ := pick p p0 p1 (fun x => ∑ i, pay (W i) l (n/d) (x i) (rival x i)) (n * (v+ε)) (by
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  let T : ℝ := ∑ i, cost (x i)
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => cost_nonneg _
  have others : ∑ i, ∑ j ∈ univ.erase i, cost (x j) = (n-1) * T := by
    have (i : Fin n) : ∑ j ∈ univ.erase i, cost (x j) = T - cost (x i) := by
      simp only [T]
      rw [← add_sum_erase univ (fun j => cost (x j)) (mem_univ i)]; ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib]
    simp [T]; ring
  have total : ∑ i, ind (¬ W i (share x i)) < 1 := by
    have a : ∑ i, ind (¬ W i (share x i)) ≤
        ∑ i, ind (¬ W i (univ.filter fun e => (rival x i e : ℕ) < x i e)) + (n-1) * T / (L+1) := by
      rw [← others, sum_div, ← sum_add_distrib]
      exact sum_le_sum fun i _ => fail_share (mono i) x i
    have b : ∑ i, cost (rival x i) ≤ (n-1) * T := by
      rw [← others]; exact sum_le_sum fun i _ => cost_rival x i
    have c : ∑ i, ind (¬ W i (univ.filter fun e => (rival x i e : ℕ) < x i e)) + l * T -
        l * (n/d) * ∑ i, cost (rival x i) ≤ n * (v+ε) := by
      refine le_trans (le_of_eq ?_) hx
      simp only [pay, sum_sub_distrib, sum_add_distrib, ← mul_sum, T]
    have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ l * (n/d) by positivity)
    have g : (n-1) * T / (L+1) ≤ s * T := by
      have := mul_le_mul_of_nonneg_right hL' T0
      calc _ = ((n:ℝ)-1) / (L+1) * T := by ring
        _ ≤ _ := this
    have g' : s * T = l * T - l * (n/d) * ((n-1) * T) := by simp only [s]; ring
    have last : (n:ℝ) * (v+ε) < 1 := by
      have q1 : l * m / d ≤ ε := by
        calc l * m / d ≤ l * m := div_le_self (by positivity) d1
          _ ≤ l * (m+1) := by nlinarith
          _ = ε := by simp only [l, ε]; field_simp
      have q2 : (n:ℝ) * (1/(n+1) + ε + ε) < 1 := by
        have : (n:ℝ) * (1/(n+1) + ε + ε) = (n + 1/2) / (n+1) := by simp only [ε]; field_simp; ring
        rw [this, div_lt_one (by positivity)]; linarith
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) q2
      simp only [v]; linarith
    linarith
  refine ⟨share x, fun i => ?_, fun i j ij => ?_⟩
  · by_contra no
    have := single_le_sum (f := fun i => ind (¬ W i (share x i))) (fun _ _ => ind_nonneg _) (mem_univ i)
    simp only [ind_true no] at this
    linarith
  · refine disjoint_left.mpr fun e a b => ?_
    exact absurd ((mem_filter.mp a).2 j ij.symm) (not_lt.mpr ((mem_filter.mp b).2 i ij).le)
