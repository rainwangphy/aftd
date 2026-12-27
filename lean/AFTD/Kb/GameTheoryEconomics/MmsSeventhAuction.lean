import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_seventh_auction

Topic: fair_division   Node: b7ec6918e9b2

Provenance: helper lemma. OP-4106, IN-2882. Adapts MmsBids in mms_quadratic_class_packing to fractional trial counts and antitone charges. See state/campaigns/subadditive_one_seventh_mms/layers.md.

For n positive and nonempty finite goods, let each player have a nonnegative antitone charge on bundles. For every nonnegative vector w suppose each player has a set D, an integer k ≥ 0, u in [0,1] and h ≥ 0 with (k+u)(n−7/8) w(D) at most the total price, and h times ((1−u)/(k+1)+u/(k+2)) at most one. Suppose every finite list of bundles whose every two distinct positions cover D has total charge at most h. Then disjoint bundles can be assigned with total charge at most n.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace MmsSeventhAuction
open Finset MmsBids
variable {α : Type} [Fintype α] [DecidableEq α] {L n : ℕ}

def won (x : α → Fin (L+2)) (y : α → Fin (L+1)) : Finset α :=
  univ.filter fun e => (y e : ℕ) < x e

noncomputable def payment (f : Finset α → ℝ) (l c : ℝ)
    (x : α → Fin (L+2)) (y : α → Fin (L+1)) : ℝ :=
  f (won x y) + l * c * cost x - l * cost y

noncomputable def price (q : (α → Fin (L+1)) → ℝ) (e : α) : ℝ :=
  ∑ y, q y * ((y e).val : ℝ)

lemma price_total (q : (α → Fin (L+1)) → ℝ) (D : Finset α) :
    (∑ e ∈ D, price q e) = ∑ y, q y * ∑ e ∈ D, ((y e).val : ℝ) := by
  simp only [price, mul_sum]
  rw [sum_comm]

lemma cost_bid {r : ℕ} (D : Finset α) (z : Fin (r+1) → α → Fin (L+1)) :
    cost (bid D z) ≤ (Fintype.card α : ℝ) +
      ∑ j : Fin r, ∑ e ∈ D, ((z j.succ e).val : ℝ) := by
  have eq : cost (bid D z) = ∑ e ∈ D, ((bid D z e).val : ℝ) := by
    symm
    exact sum_subset (subset_univ _) fun e _ he => by simp [bid, he]
  rw [eq, sum_comm (s := (univ : Finset (Fin r)))]
  refine le_trans ?_ (add_le_add (show (D.card : ℝ) ≤ Fintype.card α by
    exact_mod_cast card_le_univ D) le_rfl)
  rw [show (D.card : ℝ) = ∑ _e ∈ D, (1:ℝ) by simp, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have hs : (univ.sup fun j : Fin r => (z j.succ e).val) ≤
      ∑ j : Fin r, (z j.succ e).val :=
    Finset.sup_le fun j _ => single_le_sum (f := fun j : Fin r => (z j.succ e).val)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hr : ((univ.sup fun j : Fin r => (z j.succ e).val : ℕ) : ℝ) ≤
      ∑ j : Fin r, ((z j.succ e).val : ℝ) := by exact_mod_cast hs
  simp only [bid, he, if_true, Nat.cast_add, Nat.cast_one]
  linarith only [hr]

lemma shadow_subset {r : ℕ} (D : Finset α) (z : Fin (r+1) → α → Fin (L+1)) :
    D \ lost D z 0 ⊆ won (bid D z) (z 0) := by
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

omit [Fintype α] in
lemma shadow_cover {r : ℕ} (D : Finset α) (z : Fin (r+1) → α → Fin (L+1))
    (i j : Fin (r+1)) (ij : i ≠ j) :
    D ⊆ (D \ lost D z i) ∪ (D \ lost D z j) := by
  intro e he
  by_cases hi : e ∈ lost D z i
  · refine mem_union.mpr (.inr (mem_sdiff.mpr ⟨he,fun hj => ?_⟩))
    exact ((mem_filter.mp hi).2 j ij.symm).not_ge ((mem_filter.mp hj).2 i ij).le
  exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨he,hi⟩))

lemma respond_one (f : Finset α → ℝ) (anti : Antitone f)
    (q : (α → Fin (L+1)) → ℝ) (q0 : ∀ y, 0 ≤ q y) (q1 : ∑ y, q y = 1)
    (l c : ℝ) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (D : Finset α) (h : ℝ) (r : ℕ)
    (trial : ∀ U : Fin (r+1) → Finset α, (∀ j k, j ≠ k → D ⊆ U j ∪ U k) → ∑ j, f (U j) ≤ h) :
    ∃ x : α → Fin (L+2), ∑ y, payment f l c x y * q y ≤
      h / ((r:ℝ)+1) + l*c*(Fintype.card α + (r:ℝ)*(∑ e ∈ D, price q e)) - l*(∑ e, price q e) := by
  classical
  let w : (Fin (r+1) → α → Fin (L+1)) → ℝ := fun z => ∏ j, q (z j)
  have w0 (z) : 0 ≤ w z := prod_nonneg fun _ _ => q0 _
  have w1 : ∑ z, w z = 1 := mass (fun _ => q) fun _ => q1
  have charges : ∑ z, w z * f (D \ lost D z 0) ≤ h / ((r:ℝ)+1) := by
    have same (j : Fin (r+1)) : ∑ z, w z * f (D \ lost D z j) =
        ∑ z, w z * f (D \ lost D z 0) := by
      rw [← relabel q (fun z => f (D \ lost D z 0)) (Equiv.swap 0 j)]
      refine sum_congr rfl fun z _ => ?_
      rw [lost_swap, Equiv.swap_apply_left]
    have tot : ∑ j : Fin (r+1), ∑ z, w z * f (D \ lost D z j) ≤ h := by
      rw [sum_comm]
      calc _ ≤ ∑ z, w z * h := by
              refine sum_le_sum fun z _ => ?_
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left (trial _ (shadow_cover D z)) (w0 z)
           _ = h := by rw [← sum_mul, w1, one_mul]
    rw [sum_congr rfl fun j _ => same j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
    rw [le_div_iff₀ (by positivity), mul_comm]
    simpa only [Nat.cast_add, Nat.cast_one] using tot
  have average (j : Fin (r+1)) (A : Finset α) :
      (∑ z, w z * ∑ e ∈ A, ((z j e).val : ℝ)) = ∑ e ∈ A, price q e := by
    rw [price_total]
    apply le_antisymm
    · exact resample (fun _ : Fin (r+1) => q) (fun _ => q0) (fun _ => q1) j
        (fun z => ∑ e ∈ A, ((z j e).val : ℝ)) _ (fun z => by simp only [Function.update_self]; exact le_rfl)
    · have rev := resample (fun _ : Fin (r+1) => q) (fun _ => q0) (fun _ => q1) j
        (fun z => -(∑ e ∈ A, ((z j e).val : ℝ))) (-(∑ y, q y * ∑ e ∈ A, ((y e).val : ℝ)))
        (fun z => by simp only [Function.update_self,mul_neg,sum_neg_distrib]; exact le_rfl)
      simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at rev
      exact rev
  have costs : ∑ z, w z * cost (bid D z) ≤
      Fintype.card α + (r:ℝ) * ∑ e ∈ D, price q e := by
    calc
      _ ≤ ∑ z, w z * (Fintype.card α + ∑ j : Fin r, ∑ e ∈ D, ((z j.succ e).val : ℝ)) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cost_bid D z) (w0 z)
      _ = _ := by
        simp only [mul_add, sum_add_distrib]
        rw [← sum_mul, w1, one_mul]
        congr 1
        conv_lhs =>
          arg 2
          ext z
          rw [mul_sum]
        rw [sum_comm]
        simp_rw [average]
        simp
  have mean : (∑ z, w z * payment f l c (bid D z) (z 0)) ≤
      h / ((r:ℝ)+1) + l*c*(Fintype.card α + (r:ℝ)*(∑ e ∈ D, price q e)) - l*(∑ e, price q e) := by
    have a : ∑ z, w z * f (won (bid D z) (z 0)) ≤ h / ((r:ℝ)+1) :=
      le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (anti (shadow_subset D z)) (w0 z)) charges
    have b : ∑ z, w z * cost (z 0) = ∑ e, price q e := average 0 univ
    have ineq := sub_le_sub (add_le_add a (mul_le_mul_of_nonneg_left costs (mul_nonneg hl hc))) (le_refl (l * ∑ e, price q e))
    refine le_trans (le_of_eq ?_) ineq
    rw [← b, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold payment
    ring
  have split : ∑ z, w z * payment f l c (bid D z) (z 0) =
      ∑ ys : Fin r → α → Fin (L+1), (∏ j, q (ys j)) *
        ∑ y, payment f l c (bid D (Fin.cons y ys : Fin (r+1) → α → Fin (L+1))) y * q y := by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => α → Fin (L+1)), Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun ys _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [w, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  rw [split] at mean
  obtain ⟨ys, hy⟩ := pick (fun _ : Fin r => q) (fun _ => q0) (fun _ => q1) _ _ mean
  refine ⟨bid D (Fin.cons (fun _ => 0) ys : Fin (r+1) → α → Fin (L+1)), ?_⟩
  refine le_trans (le_of_eq ?_) hy
  refine sum_congr rfl fun y _ => ?_
  have indep : bid D (Fin.cons (fun _ => 0) ys : Fin (r+1) → α → Fin (L+1)) =
      bid D (Fin.cons y ys : Fin (r+1) → α → Fin (L+1)) := by
    funext e
    simp [bid]
  rw [indep]

lemma respond (f : Finset α → ℝ) (anti : Antitone f)
    (q : (α → Fin (L+1)) → ℝ) (q0 : ∀ y, 0 ≤ q y) (q1 : ∑ y, q y = 1)
    (l c : ℝ) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (action : ∃ (D : Finset α) (k : ℕ) (u h : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ h ∧
      ((k:ℝ)+u) * (∑ e ∈ D, price q e) * c ≤ ∑ e, price q e ∧
      h * ((1-u)/((k:ℝ)+1) + u/((k:ℝ)+2)) ≤ 1 ∧
      ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → D ⊆ U j ∪ U t) → ∑ j, f (U j) ≤ h) :
    ∃ x : α → Fin (L+2), ∑ y, payment f l c x y * q y ≤ 1 + l*c*Fintype.card α := by
  obtain ⟨D,k,u,h,u0,u1,_,costs,charges,trial⟩ := action
  obtain ⟨x,hx⟩ := respond_one f anti q q0 q1 l c hl hc D h k (trial _)
  obtain ⟨z,hz⟩ := respond_one f anti q q0 q1 l c hl hc D h (k+1) (trial _)
  rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1 = k+2 by ring] at hz
  have bound :
      (1-u)*(∑ y, payment f l c x y * q y) + u*(∑ y, payment f l c z y * q y) ≤
        1 + l*c*Fintype.card α := by
    have a := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr u1)
    have b := mul_le_mul_of_nonneg_left hz u0
    have d := mul_le_mul_of_nonneg_left costs hl
    simp only [div_eq_mul_inv] at a b charges
    linarith only [a,b,d,charges]
  by_cases e : ∑ y, payment f l c x y * q y ≤ ∑ y, payment f l c z y * q y
  · exact ⟨x, by linarith only [bound,mul_le_mul_of_nonneg_left e u0]⟩
  exact ⟨z, by linarith only [bound,mul_le_mul_of_nonneg_left (le_of_not_ge e) (sub_nonneg.mpr u1)]⟩

lemma combine [Nonempty α] (f : Fin n → Finset α → ℝ) (l c : ℝ) (hl : 0 < l)
    (reply : ∀ i (q : (α → Fin (L+1)) → ℝ), (∀ y, 0 ≤ q y) → ∑ y, q y = 1 →
      ∃ x, ∑ y, payment (f i) l c x y * q y ≤ 1 + l*c*Fintype.card α) :
    ∃ x : Fin n → α → Fin (L+2),
      ∑ i, payment (f i) l c (x i) (rival x i) ≤ n * (1 + l*c*Fintype.card α + l) := by
  classical
  let v : ℝ := 1 + l*c*Fintype.card α
  have str (i : Fin n) := minimax (X := α → Fin (L+2)) (Y := α → Fin (L+1))
    (payment (f i) l c) v l hl (reply i)
  choose p p0 p1 hp using str
  have each (i : Fin n) : ∑ x : Fin n → α → Fin (L+2), (∏ j, p j (x j)) *
      payment (f i) l c (x i) (rival x i) ≤ v + l := by
    refine resample p p0 p1 i (fun x => payment (f i) l c (x i) (rival x i)) _ fun x => ?_
    simp only [rival_update, Function.update_self]
    exact hp i _
  exact pick p p0 p1 (fun x => ∑ i, payment (f i) l c (x i) (rival x i)) (n * (v+l)) (by
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum fun i _ => each i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])

lemma charge_le (f : Fin n → Finset α → ℝ) (nn : ∀ i S, 0 ≤ f i S)
    (anti : ∀ i, Antitone (f i)) (l : ℝ) (hl : 0 < l)
    (cap : ∑ i, f i ∅ ≤ l * L / 8) (x : Fin n → α → Fin (L+2)) :
    ∑ i, f i (share x i) ≤ ∑ i, payment (f i) l ((n:ℝ)-7/8) (x i) (rival x i) := by
  let T : ℝ := ∑ i, cost (x i)
  have T0 : 0 ≤ T := sum_nonneg fun _ _ => cost_nonneg _
  have others : ∑ i, ∑ j ∈ univ.erase i, cost (x j) = ((n:ℝ)-1) * T := by
    have a (i : Fin n) : ∑ j ∈ univ.erase i, cost (x j) = T - cost (x i) := by
      simp only [T]
      rw [← add_sum_erase univ (fun j => cost (x j)) (mem_univ i)]; ring
    rw [sum_congr rfl fun i _ => a i, sum_sub_distrib]
    simp [T]; ring
  have b : ∑ i, cost (rival x i) ≤ ((n:ℝ)-1) * T := by
    rw [← others]; exact sum_le_sum fun i _ => cost_rival x i
  have bound :
      (∑ i, f i (won (x i) (rival x i))) + l * T / 8 ≤
      ∑ i, payment (f i) l ((n:ℝ)-7/8) (x i) (rival x i) := by
    simp only [payment, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    change _ ≤ (∑ i, f i (won (x i) (rival x i))) + l * ((n:ℝ)-7/8)*T - l * ∑ i, cost (rival x i)
    linarith only [mul_le_mul_of_nonneg_left b hl.le]
  refine le_trans ?_ bound
  by_cases trunc : ∃ i e, L < (x i e).val
  · obtain ⟨i,e,he⟩ := trunc
    have big : (L:ℝ) ≤ T :=
      le_trans (show (L:ℝ) ≤ ((x i e).val : ℝ) by exact_mod_cast he.le)
        (le_trans (single_le_sum (f := fun e => ((x i e).val : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (mem_univ e))
          (single_le_sum (f := fun i => cost (x i)) (fun _ _ => cost_nonneg _) (mem_univ i)))
    refine le_trans (sum_le_sum fun i _ => anti i (empty_subset _)) ?_
    refine le_trans cap (le_add_of_nonneg_of_le (sum_nonneg fun i _ => nn _ _) ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left big hl.le) (by norm_num)
  push Not at trunc
  apply le_add_of_le_of_nonneg _ (by positivity)
  refine sum_le_sum fun i _ => anti i ?_
  intro e he
  have he := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
  have hj := mem_erase.mpr ⟨hj, mem_univ j⟩
  have a := le_sup (f := fun j => (x j e : ℕ)) hj
  have b : (univ.erase i).sup (fun j => (x j e : ℕ)) ≤ L := Finset.sup_le fun j _ => trunc j e
  simp only [rival, min_eq_right b] at he
  exact Fin.lt_def.mpr (lt_of_le_of_lt a he)

end MmsSeventhAuction

theorem mms_seventh_auction {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} (hn : 0 < n) (f : Fin n → Finset α → ℝ)
    (nn : ∀ i S, 0 ≤ f i S) (anti : ∀ i, Antitone (f i))
    (price : ∀ i (w : α → ℝ), (∀ e, 0 ≤ w e) →
      ∃ (D : Finset α) (k : ℕ) (u h : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ h ∧
        ((k:ℝ)+u) * (∑ e ∈ D, w e) * ((n:ℝ)-7/8) ≤ ∑ e, w e ∧
        h * ((1-u)/((k:ℝ)+1) + u/((k:ℝ)+2)) ≤ 1 ∧
        ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → D ⊆ U j ∪ U t) → ∑ j, f i (U j) ≤ h) :
    ∃ S : Fin n → Finset α, (Pairwise fun i j => Disjoint (S i) (S j)) ∧ ∑ i, f i (S i) ≤ n := open MmsSeventhAuction MmsBids Finset in by
  classical
  let C : Finset (Fin n → Finset α) :=
    univ.filter fun S => Pairwise fun i j => Disjoint (S i) (S j)
  let F (S : Fin n → Finset α) := ∑ i, f i (S i)
  obtain ⟨S,hS,minimal⟩ := exists_min_image C F
    ⟨fun _ => ∅, mem_filter.mpr ⟨mem_univ _,fun _ _ _ => disjoint_empty_left _⟩⟩
  refine ⟨S,(mem_filter.mp hS).2,?_⟩
  change F S ≤ n
  by_contra! gap
  have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
  let c : ℝ := (n:ℝ)-7/8
  have hc : 0 < c := by unfold c; linarith
  let m : ℝ := Fintype.card α
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let l : ℝ := (F S - n) / ((2:ℝ)*n*(c*m+1))
  have hl : 0 < l := div_pos (sub_pos.mpr gap) (by positivity)
  obtain ⟨L, hL⟩ := exists_nat_gt (8 * (∑ i, f i ∅) / l)
  have cap : (∑ i, f i ∅) ≤ l*L/8 := by
    rw [div_lt_iff₀ hl] at hL
    linarith only [hL]
  obtain ⟨x,hx⟩ := combine (L := L) f l c hl (fun i q q0 q1 =>
    MmsSeventhAuction.respond (f i) (anti i) q q0 q1 l c hl.le hc.le
      (price i (MmsSeventhAuction.price q) fun e =>
        sum_nonneg fun y _ => mul_nonneg (q0 _) (Nat.cast_nonneg _)))
  have good : share x ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,fun i j ij => disjoint_left.mpr fun e a b => ?_⟩
    exact absurd ((mem_filter.mp a).2 j ij.symm) (not_lt.mpr ((mem_filter.mp b).2 i ij).le)
  have low : F S ≤ n * (1 + l*c*m + l) :=
    (minimal _ good).trans ((charge_le f nn anti l hl cap x).trans hx)
  have eq : l * ((2:ℝ)*n*(c*m+1)) = F S - n := by
    unfold l
    exact div_mul_cancel₀ _ (by positivity)
  linarith only [low,gap,eq]
