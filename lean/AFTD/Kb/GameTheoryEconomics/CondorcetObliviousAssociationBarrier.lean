import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRunDecay
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRunDeficit
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_oblivious_association_barrier

Topic: social_choice   Node: 04021bf1e722

Provenance: original. Related work: OP-4157, IN-2930. An obstruction to the positive association argument suggested for condorcet_oblivious_sampling_ceiling in state/campaigns/condorcet_oblivious_sampling_ceiling.md. The bounds in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivate the question. The rank coupling for one comparison in https://arxiv.org/pdf/1602.05807, Theorem 3, does not impose this long-run lower bound.

For any natural N and real h>0 with 2/125<h^4, some natural r and real η>0 have the following property. Let Ω be any finite type with nonnegative masses d summing to 1 and let C be any type. Use E for the sum against d and brackets for event indicators. Take maps X giving four C-valued inputs X₀,…,X₃ on Ω and Y giving a C-valued reply, a natural bin index b(x)≤N on C, a natural k and functions p_n:C→[0,1] for all natural n. Write H(x) for k≤b(x), and U_i for the event b(X_j)<b(X_i) for every j different from i. Assume E f(X₀)=E f(Y) for every real function f on C, E[H(Y)]=h, and the probability that every input bin is below k is at most (1−h)^4. For each i and every real f on C assume E([U_i]f(Y))=E([U₀]f(Y)). For each i different from zero and every nonnegative real f on C assume E([b(X_i)=b(X₀)]f(X₀)) ≤ E f(X₀)/30000000000000. Assume p₀(x)=[H(x)] and, for every n and every real f on C, E(p_(n+1)(Y) f(Y))=E(p_n(X₀)[H(Y)]f(Y)). If E p_r(Y) ≥ h^(r+1), then the probability that all four input bins are at most the reply bin is at most h+(1−h)^4−η.
-/

open Finset
set_option maxHeartbeats 2500000

theorem condorcet_oblivious_association_barrier
    (N : ℕ) (h : ℝ) (hh : 0 < h) (hh4 : 2/125 < h^4) :
    ∃ r : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {Ω C : Type} [Fintype Ω] (d : Ω → ℝ) (X : Ω → Fin 4 → C)
      (Y : Ω → C) (b : C → ℕ) (k : ℕ) (p : ℕ → C → ℝ),
      (∀ o, 0 ≤ d o) → (∑ o, d o = 1) →
      (∀ x, b x ≤ N) →
      (∀ f : C → ℝ, ∑ o, d o * f (X o 0) = ∑ o, d o * f (Y o)) →
      (∑ o, d o * (if k ≤ b (Y o) then (1:ℝ) else 0) = h) →
      (∑ o, d o * (if ∀ i, b (X o i) < k then (1:ℝ) else 0) ≤ (1-h)^4) →
      (∀ i : Fin 4, ∀ f : C → ℝ,
        (∑ o, d o * (if ∀ j, j ≠ i → b (X o j) < b (X o i) then f (Y o) else 0)) =
        ∑ o, d o * (if ∀ j, j ≠ 0 → b (X o j) < b (X o 0) then f (Y o) else 0)) →
      (∀ i : Fin 4, i ≠ 0 → ∀ f : C → ℝ, (∀ x, 0 ≤ f x) →
        (∑ o, d o * (if b (X o i) = b (X o 0) then f (X o 0) else 0)) ≤
        (1/30000000000000)*(∑ o, d o * f (X o 0))) →
      (∀ n x, 0 ≤ p n x ∧ p n x ≤ 1) →
      (∀ x, p 0 x = if k ≤ b x then 1 else 0) →
      (∀ n, ∀ f : C → ℝ, (∑ o, d o * p (n+1) (Y o) * f (Y o)) =
        ∑ o, d o * p n (X o 0) * (if k ≤ b (Y o) then f (Y o) else 0)) →
      h^(r+1) ≤ (∑ o, d o * p r (Y o)) →
      (∑ o, d o * (if ∀ i, b (X o i) ≤ b (Y o) then (1:ℝ) else 0)) ≤ h+(1-h)^4-η := by
  classical
  obtain ⟨r,η,hη,deficit⟩ := condorcet_oblivious_run_deficit h ((1/10000:ℝ)^N)
    hh (by positivity) hh4
  refine ⟨r,η,hη,?_⟩
  intro Ω C inst d X Y b k p hd hs hb stat high low sym coll hp _init step run
  let w (x : C) : ℝ := (1/10000:ℝ)^(b x)
  let u (o : Ω) := w (X o 0)
  let v (o : Ω) := if k ≤ b (Y o) then w (Y o) else 0
  let a (o : Ω) := if ∀ j, j ≠ 0 → b (X o j) < b (X o 0) then (1:ℝ) else 0
  let c (o : Ω) := if ∃ j, j ≠ 0 ∧ b (X o j) = b (X o 0) then (1:ℝ) else 0
  let e (o : Ω) := if k ≤ b (Y o) ∧ ¬(∀ i, b (X o i) ≤ b (Y o)) then (1:ℝ) else 0
  let D := ∑ o, d o * e o
  let P (n : ℕ) (o : Ω) := p n (X o 0)
  let Q (n : ℕ) (o : Ω) := w (Y o) * p (n+1) (Y o)
  have hw (x) : 0 ≤ w x := by unfold w; positivity
  have hw' (x) : w x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he (o) : 0 ≤ e o := by unfold e; split <;> norm_num
  have ha (o) : 0 ≤ a o ∧ a o ≤ 1 := by unfold a; split <;> norm_num
  have hcol (o) : 0 ≤ c o ∧ c o ≤ 1 := by unfold c; split <;> norm_num
  have hdom (o) : v o ≤ (a o + c o + 1/10000)*u o+e o := by
    have hu : 0 ≤ u o := hw _
    have ha0 := (ha o).1
    have hc0 := (hcol o).1
    have he0 := he o
    unfold v
    split_ifs with hy
    · by_cases good : ∀ i, b (X o i) ≤ b (Y o)
      · have hi : w (Y o) ≤ u o :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (good 0)
        by_cases hx : ∀ j, j ≠ 0 → b (X o j) < b (X o 0)
        · have hm : a o = 1 := if_pos hx
          rw [hm]
          nlinarith only [hi,hu,he0,mul_nonneg hc0 hu]
        by_cases hc : ∃ j, j ≠ 0 ∧ b (X o j) = b (X o 0)
        · have hm : c o = 1 := if_pos hc
          rw [hm]
          nlinarith only [hi,hu,he0,mul_nonneg ha0 hu]
        push Not at hx
        obtain ⟨j,hj,hx⟩ := hx
        have hs' : b (X o 0) + 1 ≤ b (Y o) :=
          (lt_of_le_of_ne hx (Ne.symm fun h => hc ⟨j,hj,h⟩)).trans_le (good j)
        have hz : w (Y o) ≤ (1/10000:ℝ)^(b (X o 0)+1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs'
        rw [pow_succ] at hz
        change w (Y o) ≤ u o * (1/10000) at hz
        nlinarith only [hz,he0,mul_nonneg hc0 hu,mul_nonneg ha0 hu]
      · have hm : e o = 1 := if_pos ⟨hy,good⟩
        rw [hm]
        exact le_add_of_nonneg_of_le (by positivity) (hw' _)
    · positivity
  have hc (n) : ∑ o, d o * a o * (Q n o)^4 ≤ (1/4)*∑ o, d o * (Q n o)^4 := by
    let I (o : Ω) (i : Fin 4) := if ∀ j, j ≠ i → b (X o j) < b (X o i)
      then (Q n o)^4 else 0
    have unique (o : Ω) : ∑ i, I o i ≤ (Q n o)^4 := by
      by_cases existsTop : ∃ i, ∀ j, j ≠ i → b (X o j) < b (X o i)
      · obtain ⟨i,hi⟩ := existsTop
        rw [sum_eq_single i]
        · exact le_of_eq (if_pos hi)
        · intro j _ hj
          exact if_neg fun h => (hi j hj).not_gt (h i (Ne.symm hj))
        · simp
      · have h0 (i) : I o i = 0 := if_neg fun h => existsTop ⟨i,h⟩
        simp only [h0, sum_const_zero]
        positivity
    have eq (i) : (∑ o, d o * I o i) = ∑ o, d o * a o * (Q n o)^4 := by
      trans ∑ o, d o * I o 0
      · exact sym i (fun x => (w x * p (n+1) x)^4)
      apply sum_congr rfl
      intro o _
      simp only [I,a]
      split <;> ring
    have h : ∑ i, ∑ o, d o * I o i ≤ ∑ o, d o * (Q n o)^4 := by
      rw [sum_comm]
      exact sum_le_sum fun o _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (unique o) (hd o)
    simp_rw [eq] at h
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    norm_num at h
    linarith only [h]

  have hr (n) : ∑ o, d o * c o * (u o * P n o)^4 ≤
      (1/10000000000000)*∑ o, d o * (u o * P n o)^4 := by
    let S : Finset (Fin 4) := univ.erase 0
    let A (o : Ω) (i : Fin 4) :=
      if b (X o i) = b (X o 0) then (u o * P n o)^4 else 0
    have unionB (o) : c o * (u o * P n o)^4 ≤ ∑ i ∈ S, A o i := by
      have nn (i) (_ : i ∈ S) : 0 ≤ A o i := by unfold A; split <;> positivity
      unfold c
      split_ifs with hx
      · obtain ⟨i,hi,hi'⟩ := hx
        rw [one_mul]
        apply le_trans _ (single_le_sum nn (show i ∈ S from mem_erase.mpr ⟨hi,mem_univ _⟩))
        exact le_of_eq (if_pos hi').symm
      · rw [zero_mul]
        exact sum_nonneg nn
    calc
      _ ≤ ∑ o, ∑ i ∈ S, d o * A o i := by
        apply sum_le_sum
        intro o _
        rw [← mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (unionB o) (hd o)
      _ ≤ ∑ _i ∈ S, (1/30000000000000)*∑ o, d o * (u o * P n o)^4 := by
        rw [sum_comm]
        exact sum_le_sum fun i hi => coll i (mem_erase.mp hi).1
          (fun x => (w x * p n x)^4) (fun x => by positivity)
      _ = _ := by rw [sum_const,show #S=3 by decide,nsmul_eq_mul]; ring
  have hflow (n) : ∑ o, d o * P n o * v o * (Q n o)^3 = ∑ o, d o * (Q n o)^4 := by
    have eq := step n (fun x => w x * (w x * p (n+1) x)^3)
    symm
    refine Eq.trans ?_ (Eq.trans eq ?_)
    · exact sum_congr rfl (fun o _ => by dsimp only [Q]; ring)
    · refine sum_congr rfl fun o _ => ?_
      dsimp only [P,Q,v]
      split <;> ring
  have hstat (n) : ∑ o, d o * (Q n o)^4 = ∑ o, d o * (u o * P (n+1) o)^4 :=
    (stat (fun x => (w x * p (n+1) x)^4)).symm
  have hQ (n o) : 0 ≤ Q n o ∧ Q n o ≤ 1 :=
    ⟨mul_nonneg (hw _) (hp _ _).1,
      (mul_le_of_le_one_right (hw _) (hp _ _).2).trans (hw' _)⟩
  have decay := condorcet_oblivious_run_decay d u v a c e P Q D hd hs
    (fun _ => hw _) (fun _ => hw' _) (fun o => by unfold v; split; exact hw _; exact le_rfl)
    (fun _ _ => hp _ _) hQ ha hcol he le_rfl hdom hr hc hflow hstat r
  have gap : η ≤ D := by
    by_contra! hD
    have small := deficit d u (P r) D hd hs
      (fun o => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hb (X o 0)))
      (fun _ => (hp _ _).1) hD decay
    have equal : ∑ o, d o * P r o = ∑ o, d o * p r (Y o) := stat (p r)
    exact run.not_gt (equal ▸ small)
  have bound (o : Ω) :
      d o * (if ∀ i, b (X o i) ≤ b (Y o) then (1:ℝ) else 0) + d o * e o ≤
      d o * (if k ≤ b (Y o) then 1 else 0) +
      d o * (if ∀ i, b (X o i) < k then 1 else 0) := by
    have hd0 := hd o
    unfold e
    by_cases hwins : ∀ i, b (X o i) ≤ b (Y o)
    · by_cases hy : k ≤ b (Y o)
      · rw [if_pos hwins,if_pos hy,if_neg (show ¬(k ≤ b (Y o) ∧ ¬ (∀ i, b (X o i) ≤ b (Y o))) from fun h => h.2 hwins)]
        split <;> linarith
      · have hall : ∀ i, b (X o i) < k := fun i => lt_of_le_of_lt (hwins i) (not_le.mp hy)
        simp [hwins,hy,hall]
    · simp only [if_neg hwins]
      split_ifs <;> first | linarith | tauto
  have endB := sum_le_sum (s:=univ) fun o _ => bound o
  rw [sum_add_distrib,sum_add_distrib,high] at endB
  unfold D at gap
  linarith only [endB,gap,low]
