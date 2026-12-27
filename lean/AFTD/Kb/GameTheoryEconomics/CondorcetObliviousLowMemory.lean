import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousPathPrice
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRunDecay
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRunDeficit
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_oblivious_low_memory

Topic: social_choice   Node: 7fa7dc673418

Provenance: helper lemma. OP-4157, IN-2930. Necessary conditions for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. The fixed point and independent draws are motivated by https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For background on binary renewal correlations see https://doi.org/10.1007/s10955-022-02893-8. This statement concerns stationary transitions, with no claim on arbitrary mixtures of reply laws.

Fix N and 0<a₀<h≤1 with a₀⁴>2/125. There are a natural r and a positive η for which the following holds. Use a finite probability space with masses d, four inputs Xᵢ and a reply Y taking values in a type C, a bin map b:C→ℕ bounded by N, a natural k, and real functions p_n,q_n on C. Write H(x)=[b(x)≥k], U_i=[all other input bins are strictly below that of Xᵢ]. Assume X₀ and Y have the same law, E H(Y)=h and the probability of all inputs below k is at most (1−h)^4. Assume E(U_i f(Y))=E(U₀ f(Y)) for each i and all real f on C, and E([b(Xᵢ)=b(X₀)] f(X₀))≤ E f(X₀)/30000000000000 for i≠0 and nonnegative f. Require p_n in [0,1], p₀=q₀=H and for all n and real f on C, E(p_(n+1)(Y) f(Y))=E(p_n(X₀) H(Y) f(Y)), E(f(X₀) q_(n+1)(X₀))=E(f(X₀) q_n(Y)). If E((1−H(Y)) max(q_n(Y)−h,0)) ≤ η for n≤r, then the probability of every input bin being at most the reply bin is at most h+(1−h)^4−η.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_low_memory
    (N : ℕ) (a₀ h : ℝ) (ha₀ : 0 < a₀) (ha₄ : 2/125 < a₀^4) (hlt : a₀ < h) (hh1 : h ≤ 1) :
    ∃ r : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ {Ω C : Type} [Fintype Ω] (d : Ω → ℝ) (X : Ω → Fin 4 → C)
      (Y : Ω → C) (b : C → ℕ) (k : ℕ) (p q : ℕ → C → ℝ),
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
      (∀ x, q 0 x = if k ≤ b x then 1 else 0) →
      (∀ n, ∀ f : C → ℝ, (∑ o, d o * f (X o 0) * q (n+1) (X o 0)) =
        ∑ o, d o * f (X o 0) * q n (Y o)) →
      (∀ n, n ≤ r → (∑ o, d o * (1-(if k ≤ b (Y o) then 1 else 0)) *
        max (q n (Y o)-h) 0) ≤ η) →
      (∑ o, d o * (if ∀ i, b (X o i) ≤ b (Y o) then (1:ℝ) else 0)) ≤ h+(1-h)^4-η := by
  classical
  obtain ⟨r,κ,hκ,deficit⟩ := condorcet_oblivious_run_deficit a₀ ((1/10000:ℝ)^N)
    ha₀ (by positivity) ha₄
  have hh := ha₀.trans hlt
  have Δ := pow_lt_pow_left₀ hlt ha₀.le (Nat.succ_ne_zero r)
  let η := min κ ((h^(r+1)-a₀^(r+1))/((r:ℝ)^2+1))
  have hη : 0 < η := lt_min hκ (div_pos (sub_pos.mpr Δ) (by positivity))
  refine ⟨r,η,hη,?_⟩
  intro Ω C inst d X Y b k p q hd hs hb stat high low sym coll hp init step qinit forward price
  have run : a₀^(r+1) ≤ ∑ o, d o * p r (Y o) := by
    let H (x : C) : ℝ := if k ≤ b x then 1 else 0
    have half (n) (f : C → ℝ) : (∑ o, d o * p (n+1) (Y o) * f (Y o)) =
        ∑ o, d o * p n (X o 0) * (H (Y o) * f (Y o)) := by
      simpa only [H,ite_mul, one_mul, zero_mul] using step n f
    have z := condorcet_oblivious_path_price d (fun o => X o 0) Y H p q h η r
      hd hs hh.le hh1 hη.le (by intro x; unfold H; split <;> norm_num)
      stat high hp init qinit half forward price
    have u : η ≤ (h^(r+1)-a₀^(r+1))/((r:ℝ)^2+1) := min_le_right _ _
    have v := (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2+1)).mp u
    linarith only [z,v,hη]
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
    apply le_trans (show η ≤ κ from min_le_left _ _)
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
      split_ifs <;> linarith
  have endB := sum_le_sum (s:=univ) fun o _ => bound o
  rw [sum_add_distrib,sum_add_distrib,high] at endB
  unfold D at gap
  linarith only [endB,gap,low]
