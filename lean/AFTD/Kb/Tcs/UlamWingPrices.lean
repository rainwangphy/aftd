import AFTD.Prelude
import AFTD.Kb.Tcs.UlamOrderPromotion
import AFTD.Kb.Tcs.UlamThreeCommonOrders
import AFTD.Kb.Tcs.UlamTwoCentersSharp
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_wing_prices

Topic: combinatorics   Node: 783ea2cef2eb

Provenance: helper lemma. OP-4544, IN-4094. Auxiliary result for ulam_three_anticode on the question in arXiv:2403.02276, Conjecture 1, and arXiv:2612.40620, Section 6. The source papers do not assert this auxiliary claim. See state/campaigns/ulam_three_anticode/promotion.md.

Let Q have size four. Let c and the at most nine other words T all have different orders on Q and each word in T be within distance one on Q of c. Take real scores a in [0,1] and references p in (0,1] on T. At most three references exceed one fifth and the sum of the positive parts of 5p−1 is at most three. For all ordered pairs i,j in T at distance greater than one on Q with a(i)>p(i), require (1−p(i))a(j) ≤ p(j)(1−a(i)). Some K contained in T of size at most six satisfies sum of a on T plus sum of a on T outside K at most three.
-/

open Finset UBound UPoint
open scoped Classical
namespace UWing
variable {n : ℕ} {Q : Pool n} {T : Fam n} {c : Word n}

lemma counts (size : Q.card = 4)
    (fresh : c ∉ T) (near : ∀ i ∈ T, UBound.dist c i Q ≤ 1)
    (sep : ∀ a ∈ insert c T, ∀ b ∈ insert c T, Same a b Q → a = b)
    {X Y : Fam n} (xt : X ⊆ T) (yx : Y ⊆ X)
    (cost : ∀ i ∈ Y, ∀ j ∈ X, UBound.dist i j Q ≤ 1) :
    (0 < Y.card → X.card ≤ 5) ∧ (2 ≤ Y.card → X.card ≤ 3) ∧ Y.card ≤ 3 := by
  have xc : c ∉ X := fun e => fresh (xt e)
  have yc : c ∉ Y := fun e => xc (yx e)
  have sub : insert c X ⊆ insert c T := insert_subset_insert c xt
  have allies (a) (ha : a ∈ insert c Y) (b) (hb : b ∈ insert c X) :
      UBound.dist a b Q ≤ 1 := by
    rcases mem_insert.mp ha with rfl|ay
    · rcases mem_insert.mp hb with rfl|bx
      · have h : UBound.dist b b Q ≤ (∅ : Pool n).card :=
          dist_le (by simpa using Same.refl b Q)
        simpa using h.trans (show (∅ : Pool n).card ≤ 1 by simp)
      exact near b (xt bx)
    rcases mem_insert.mp hb with rfl|bx
    · rw [UBound.dist_symm]
      exact near a (xt (yx ay))
    exact cost a ay b bx
  have last (hy : 2 ≤ Y.card) : X.card ≤ 3 := by
    by_contra! big
    have h := ulam_three_common_orders Q (insert c X) (insert c Y)
      (fun a ha b hb => sep a (sub ha) b (sub hb))
      (by rw [card_insert_of_notMem xc]; omega) (insert_subset_insert c yx)
      (by rw [card_insert_of_notMem yc]; omega) allies
    rw [card_insert_of_notMem xc,size] at h
    omega
  refine ⟨?_,last,by have := card_le_card yx; by_cases e : 2 ≤ Y.card <;> [have := last e; skip] <;> omega⟩
  intro pos
  obtain ⟨b,by'⟩ := card_pos.mp pos
  have bt : b ∈ T := xt (yx by')
  have bad : ¬ Same c b Q := by
    intro same
    exact fresh ((sep c (mem_insert_self c _) b (mem_insert_of_mem bt) same).symm ▸ bt)
  have h := ulam_two_centers_sharp Q size.ge c b bad (near b bt) (insert c X)
    (allies c (mem_insert_self c _)) (allies b (mem_insert_of_mem by'))
  have inj : Set.InjOn (fun i => UPoint.read i Q) ↑(insert c X) :=
    fun i hi j hj eq => sep i (sub hi) j (sub hj) (same_read eq)
  rw [card_image_of_injOn inj,card_insert_of_notMem xc,size] at h
  omega

end UWing
open Finset UBound UPoint
open scoped Classical
set_option maxHeartbeats 720000

theorem ulam_wing_prices {n : ℕ} (Q : Pool n) (size : Q.card = 4)
    (c : Word n) (T : Fam n) (small : T.card ≤ 9) (fresh : c ∉ T)
    (near : ∀ i ∈ T, UBound.dist c i Q ≤ 1)
    (sep : ∀ a ∈ insert c T, ∀ b ∈ insert c T, Same a b Q → a = b)
    (a p : Word n → ℝ) (hp : ∀ i ∈ T, 0 < p i ∧ p i ≤ 1)
    (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1)
    (few : (T.filter fun i => 1 < 5 * p i).card ≤ 3)
    (amount : (∑ i ∈ T, max 0 (5 * p i - 1)) ≤ 3)
    (cost : ∀ i ∈ T, ∀ j ∈ T, 1 < UBound.dist i j Q → p i < a i →
      (1-p i)*a j ≤ p j*(1-a i)) :
    ∃ K ⊆ T, K.card ≤ 6 ∧ (∑ i ∈ T, a i) + (∑ i ∈ T \ K, a i) ≤ 3 := by
  classical
  let H := T.filter fun i => p i < a i
  let D := T.filter fun i => 1 < 5 * p i
  have ht : H ⊆ T := filter_subset _ _
  have hh (i) (hi : i ∈ H) (j) (hj : j ∈ H) : UBound.dist i j Q ≤ 1 := by
    by_contra! e
    have ai := (mem_filter.mp hi).2
    have aj := (mem_filter.mp hj).2
    have h := cost i (ht hi) j (ht hj) e ai
    have u := mul_lt_mul_of_pos_left aj (sub_pos.mpr (ai.trans_le (ha i (ht hi)).2))
    linarith only [h,u,mul_lt_mul_of_pos_left ai (hp j (ht hj)).1]
  have h3 := (UWing.counts size fresh near sep ht (Subset.refl _) hh).2.2
  have sub : H ∪ D ⊆ T := union_subset ht (filter_subset _ _)
  have six : (H ∪ D).card ≤ 6 := (card_union_le H D).trans (Nat.add_le_add h3 few)
  obtain ⟨K,hk,kt,sz⟩ := exists_subsuperset_card_eq sub
    (le_min six (card_le_card sub)) (min_le_right 6 T.card)
  have missing : (T \ K).card ≤ 3 := by
    rw [card_sdiff_of_subset kt,sz]
    omega
  refine ⟨K,kt,by omega,?_⟩
  have light (i) (it : i ∈ T) (ik : i ∉ K) : 5 * p i ≤ 1 := by
    by_contra! gt
    exact ik (hk (mem_union_right _ (show i ∈ D from mem_filter.mpr ⟨it,gt⟩)))
  let w (i : Word n) : ℝ := if i ∈ K then 1 else 2
  have pay (f : Word n → ℝ) (U : Fam n) :
      (∑ i ∈ U, w i * f i) = (∑ i ∈ U, f i) + (∑ i ∈ U \ K, f i) := by
    have eq : U \ K = U.filter (fun i => i ∉ K) := by ext i; simp
    rw [eq,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ K <;> simp [w,h]
    ring
  obtain ⟨X,xt,Y,yx,promote,close,le⟩ := ulam_order_promotion Q T a p w hp ha cost
  obtain ⟨one,two,three⟩ := UWing.counts size fresh near sep xt yx close
  have cov : (∑ i ∈ Y, w i) = (Y.card : ℝ) := by
    have yes (i) (iy : i ∈ Y) : w i = 1 := by
      have mem : i ∈ H := mem_filter.mpr ⟨xt (yx iy),promote i iy⟩
      exact if_pos (hk (mem_union_left _ mem))
    rw [sum_congr rfl yes]
    simp
  rw [pay,cov] at le
  let U := X \ Y
  have ut : U ⊆ T := sdiff_subset.trans xt
  have uc : U.card = X.card - Y.card := card_sdiff_of_subset yx
  have pc : 5 * (∑ i ∈ U, w i * p i) ≤ (U.card : ℝ) + 6 := by
    have b : (∑ i ∈ U, max 0 (5 * p i - 1)) ≤ 3 :=
      (sum_le_sum_of_subset_of_nonneg ut (fun i _ _ => le_max_left _ _)).trans amount
    have a1 : 5 * (∑ i ∈ U, p i) ≤ (U.card : ℝ) + 3 := by
      have e := sum_le_sum (s:=U) (f:=fun i => 5 * p i - 1)
        (fun _ _ => le_max_right (0:ℝ) _)
      rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at e
      linarith only [e,b]
    have a2 : 5 * (∑ i ∈ U \ K, p i) ≤ 3 := by
      rw [mul_sum]
      have bound : (U \ K).card ≤ 3 := (card_le_card (sdiff_subset_sdiff ut (Subset.refl K))).trans missing
      calc
        _ ≤ ∑ _i ∈ U \ K, (1 : ℝ) := sum_le_sum fun i hi =>
            light _ (ut (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2
        _ ≤ _ := by simpa using (show ((U \ K).card:ℝ) ≤ 3 by exact_mod_cast bound)
    rw [pay]
    linarith only [a1,a2]
  have single : (∑ i ∈ U, w i * p i) ≤ (U.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ U, (1:ℝ) := by
        refine sum_le_sum fun i hi => ?_
        by_cases k : i ∈ K
        · simpa [w,k] using (hp i (ut hi)).2
        simp only [w,if_neg k]
        linarith only [light i (ut hi) k]
      _ = _ := by simp
  change _ ≤ _ + ∑ i ∈ U, w i * p i at le
  apply le.trans
  by_cases y : 2 ≤ Y.card
  · have h : (Y.card : ℝ) + U.card ≤ 3 := by
      exact_mod_cast (show Y.card + U.card ≤ 3 by have := two y; omega)
    linarith only [h,single]
  have h : 5 * (Y.card : ℝ) + U.card ≤ 9 := by
    have := card_le_card xt
    exact_mod_cast (show 5 * Y.card + U.card ≤ 9 by by_cases e : 0 < Y.card <;> [have := one e; skip] <;> omega)
  linarith only [h,pc]
