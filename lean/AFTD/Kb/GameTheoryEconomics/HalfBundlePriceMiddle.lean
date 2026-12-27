import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMixedForest
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceMarkedCover
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceThirds
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceSparseTransport
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBandReserve
import AFTD.Kb.Optimization.EconCSLibLinearProgrammingLpStrongDuality
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundlePricePad
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceForestDecomposition
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Optimization.EconCSLibLinearProgrammingPrimalFeasible
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceTrackLabels
import AFTD.Kb.Optimization.EconCSLibLinearProgrammingDualFeasible

/-!
# half_bundle_price_middle

Topic: fair_division   Node: cbe962d5cb89

Provenance: helper lemma. OP-4146, middle range of half_bundle_price_two_exception_reserve. The original conditional success question is open.

Let f and x be nonnegative rectangular real matrices on rows and goods. Each row sum of x is at most one and each column sum at most 1−b−d, for positive b,d with sum between 1/3 and 7/15. Two lotteries on bundles have per-good inclusion probabilities at most b,d respectively. Each has a monotone grant price zero at the empty bundle and nonnegative bids on requests. For each cover of a request by two grants, at least one grant price is at least the bid. If W bounds the sum of any two disjoint grant prices and the f-score of any partial matching avoiding those grants, then 6/7 of the sum of the entrywise inner product of x and f and both expected bids is at most W.
-/

section
open Finset
set_option maxHeartbeats 1200000

theorem half_bundle_price_variable_pad
    {I G : Type} [Fintype I] [Fintype G] (f x : I → G → ℝ) (r : ℝ) (lo : 3 ≤ r) (up : r ≤ 4)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1) (hc : ∀ e, r * (∑ i, x i e) ≤ 2) :
    ∃ (s : (I ⊕ (I × Fin 2) ⊕ G) → ℝ) (F X : (I ⊕ (I × Fin 2) ⊕ G) → (G ⊕ G ⊕ (I × Fin 5)) → ℝ),
      (∀ a b, 0 ≤ F a b) ∧ (∀ a b, 0 ≤ X a b) ∧
      (∀ a, (∑ b, X a b) = s a) ∧ (∀ b, (∑ a, X a b) = 2) ∧
      (∀ a, 3 ≤ s a ∧ s a ≤ 4) ∧ (∀ a, s a = r ∨ ∀ e, F a e = 0) ∧
      r * (∑ i, ∑ e, x i e * f i e) = (∑ a, ∑ b, X a b * F a b) ∧
      (∀ i e, F (.inl i) (.inl e) = f i e) ∧
      (∀ a b, F (.inr a) b = 0) ∧ (∀ a b, F a (.inr b) = 0) := by
  classical
  let s : I ⊕ (I × Fin 2) ⊕ G → ℝ := Sum.elim (fun _ => r) (Sum.elim (fun _ => (10-r)/2) (fun _ => 4))
  let F : (I ⊕ (I × Fin 2) ⊕ G) → (G ⊕ G ⊕ (I × Fin 5)) → ℝ :=
    fun a b => match a, b with
    | .inl i, .inl e => f i e
    | _, _ => 0
  let X : (I ⊕ (I × Fin 2) ⊕ G) → (G ⊕ G ⊕ (I × Fin 5)) → ℝ :=
    fun a b => match a, b with
    | .inl i, .inl e => r * x i e
    | .inl i, .inr (.inl _) => 0
    | .inl i, .inr (.inr t) => if i = t.1 then (r - r*(∑ e, x i e))/5 else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl _), .inr (.inl _) => 0
    | .inr (.inl i), .inr (.inr t) => if i.1 = t.1 then (10-r)/10 else 0
    | .inr (.inr s), .inl e =>
        if s = e then 2 - r * (∑ i, x i e) else 0
    | .inr (.inr s), .inr (.inl t) => if s = t then 2 else 0
    | .inr (.inr s), .inr (.inr t) => r/5 * x t.1 s
  refine ⟨s,F,X,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|a) (e|b) <;> simp [F,hf]
  · have hn : 0 ≤ r := by linarith
    have hrow (i) : 0 ≤ (r-r*(∑ e, x i e))/5 := by
      linarith only [mul_le_mul_of_nonneg_left (hr i) hn]
    have hcol (e) : 0 ≤ 2-r*(∑ i, x i e) := sub_nonneg.mpr (hc e)
    rintro (i|(j|a)) (e|(u|t)) <;> simp only [X] <;>
      first
      | exact le_rfl
      | exact mul_nonneg hn (hx _ _)
      | exact mul_nonneg (div_nonneg hn (by norm_num)) (hx _ _)
      | split <;> first | exact le_rfl | exact hrow _ | exact hcol _ | linarith
  · rintro (i|(j|a)) <;>
      simp only [Fintype.sum_sum_type,Fintype.sum_prod_type_right, X, s, Sum.elim_inl,Sum.elim_inr,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] <;>
      simp [← mul_sum] <;> ring
  · rintro (e|(u|t)) <;>
      simp only [Fintype.sum_sum_type,Fintype.sum_prod_type, X,Fin.sum_univ_two,sum_add_distrib] <;>
      simp [← mul_sum] <;> ring
  · rintro (i|(j|a)) <;> simp only [s, Sum.elim_inl, Sum.elim_inr] <;> constructor <;> linarith
  · rintro (i|j)
    · exact Or.inl rfl
    exact Or.inr (fun e => by cases e <;> rfl)
  · simp [Fintype.sum_sum_type, F, X, mul_sum, ← mul_assoc]
  · intro i e
    rfl
  · intro a b
    cases b <;> rfl
  · intro a b
    cases a <;> rfl
end

section
noncomputable section
namespace HalfMargin
open Finset
set_option maxHeartbeats 1800000
variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

def balance (s : I → ℝ) (x : I → G → ℝ) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = s i) ∧ (∀ j, ∑ i, x i j = 2)

def price (f x : I → G → ℝ) := ∑ i, ∑ j, x i j * f i j

lemma optimal (s : I → ℝ) (f x : I → G → ℝ) (hx : balance s x) :
    ∃ y : I → G → ℝ, balance s y ∧ ∀ z, balance s z → price f z ≤ price f y := by
  have hc : IsCompact {z : I → G → ℝ | balance s z} := by
    refine (isCompact_Icc (a := (0 : I → G → ℝ)) (b := fun i _ => s i)).of_isClosed_subset ?_ ?_
    · unfold balance
      simp only [Set.setOf_and, Set.setOf_forall]
      repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro) |
        apply isClosed_eq | apply isClosed_le
      all_goals fun_prop
    intro z hz
    exact ⟨hz.1,fun i j =>
      (single_le_sum (f:=z i) (fun k _ => hz.1 i k) (mem_univ j)).trans (hz.2.1 i).le⟩
  have hp : Continuous (price f) := by unfold price; fun_prop
  exact hc.exists_isMaxOn ⟨x,hx⟩ hp.continuousOn

lemma dual (s : I → ℝ) (f y : I → G → ℝ) (hy : balance s y)
    (hmax : ∀ z, balance s z → price f z ≤ price f y) :
    ∃ a : I → ℝ, ∃ b : G → ℝ, (∀ i j, f i j ≤ a i + b j) ∧
      (∑ i, s i * a i) + (∑ j, 2 * b j) ≤ price f y := by
  classical
  let N := Fintype.card (I × G)
  let σ : (I × G) ≃ Fin N := Fintype.equivFin _
  let A (s : (I ⊕ G) ⊕ (I ⊕ G)) (k : Fin N) : ℝ :=
    match s with
    | .inl (.inl i) => if (σ.symm k).1 = i then 1 else 0
    | .inl (.inr j) => if (σ.symm k).2 = j then 1 else 0
    | .inr (.inl i) => if (σ.symm k).1 = i then -1 else 0
    | .inr (.inr j) => if (σ.symm k).2 = j then -1 else 0
  let B : (I ⊕ G) ⊕ (I ⊕ G) → ℝ :=
    Sum.elim (Sum.elim s (fun _ => 2)) (Sum.elim (fun i => - s i) (fun _ => -2))
  let C (k : Fin N) := - f (σ.symm k).1 (σ.symm k).2
  let mat (z : Fin N → ℝ) (i : I) (j : G) := z (σ (i,j))
  have eq (z : Fin N → ℝ) : (∀ s, B s ≤ ∑ k, A s k * z k) ↔
      (∀ i, ∑ j, mat z i j = s i) ∧ (∀ j, ∑ i, mat z i j = 2) := by
    have row (i : I) :
        (∑ k, A (.inl (.inl i)) k * z k) = ∑ j, mat z i j := by
      rw [← Equiv.sum_comp σ, Fintype.sum_prod_type]
      simp [A,mat,ite_mul]
    have col (j : G) :
        (∑ k, A (.inl (.inr j)) k * z k) = ∑ i, mat z i j := by
      rw [← Equiv.sum_comp σ, Fintype.sum_prod_type]
      simp [A,mat,ite_mul]
    have neg (s : I ⊕ G) : (∑ k, A (.inr s) k * z k) = - ∑ k, A (.inl s) k * z k := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro k _
      cases s <;> simp [A,ite_mul] <;> split <;> simp
    constructor
    · intro h
      constructor
      · intro i
        have h1 := h (.inl (.inl i))
        have h2 := h (.inr (.inl i))
        rw [row] at h1
        rw [neg (.inl i),row] at h2
        simp [B] at h1 h2
        linarith
      intro j
      have h1 := h (.inl (.inr j))
      have h2 := h (.inr (.inr j))
      rw [col] at h1
      rw [neg (.inr j),col] at h2
      simp [B] at h1 h2
      linarith
    rintro ⟨hr,hc⟩ ((i|j)|(i|j)) <;> simp [neg,row,col,hr,hc,B]
  have feas : EconCSLib.LinearProgramming.PrimalFeasible A B := by
    refine ⟨fun k => y (σ.symm k).1 (σ.symm k).2,(eq _).mpr ?_,fun k => hy.1 _ _⟩
    simpa [mat] using hy.2
  have bound (z : Fin N → ℝ) (hz : ∀ s, B s ≤ ∑ k, A s k * z k)
      (hn : ∀ k, 0 ≤ z k) : - price f y ≤ ∑ k, C k * z k := by
    have h := hmax (mat z) ⟨fun _ _ => hn _,(eq z).mp hz⟩
    rw [← Equiv.sum_comp σ,Fintype.sum_prod_type]
    simpa [C,mat,price,mul_comm] using neg_le_neg h
  obtain ⟨u,hu,he⟩ := EconCSLib.LinearProgramming.lp_strong_duality A B C _ feas bound
  let a i := u (.inr (.inl i)) - u (.inl (.inl i))
  let b j := u (.inr (.inr j)) - u (.inl (.inr j))
  refine ⟨a,b,fun i j => ?_,?_⟩
  · have h := hu.2 (σ (i,j))
    simp [Fintype.sum_sum_type,A,C,mul_ite] at h
    unfold a b
    linarith
  simp only [Fintype.sum_sum_type,B,Sum.elim_inl,Sum.elim_inr,mul_neg, sum_neg_distrib,
    ← sum_mul] at he
  simp only [a,b, mul_sub,sub_mul,sum_sub_distrib,← mul_sum,fun i (x : ℝ) => mul_comm (s i) x]
  linarith

lemma accounting (s : I → ℝ) (y : I → G → ℝ) (hy : balance s y) (a : I → ℝ) (b : G → ℝ) :
    price (fun i j => a i + b j) y = (∑ i, s i * a i) + (∑ j, 2 * b j) := by
  unfold price
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp_rw [← sum_mul,hy.2.1]
  rw [sum_comm]
  simp_rw [← sum_mul,hy.2.2]

end HalfMargin
end

open Finset HalfMargin
set_option maxHeartbeats 1800000
theorem half_bundle_price_variable_dual
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (s : I → ℝ) (f x : I → G → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (hr : ∀ i, ∑ j, x i j = s i) (hc : ∀ j, ∑ i, x i j = 2) :
    ∃ (y : I → G → ℝ) (a : I → ℝ) (b : G → ℝ), (∀ i j, 0 ≤ y i j) ∧
      (∀ i, ∑ j, y i j = s i) ∧ (∀ j, ∑ i, y i j = 2) ∧
      (∑ i, ∑ j, x i j * f i j) ≤ (∑ i, ∑ j, y i j * f i j) ∧
      (∀ i j, f i j ≤ a i + b j) ∧ (∀ i j, 0 < y i j → f i j = a i + b j) ∧
      ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
        ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e) := by
  obtain ⟨v,hv,hmax⟩ := HalfMargin.optimal s f x ⟨hx,hr,hc⟩
  obtain ⟨y,hy,hy1,hy2,hxy,peel⟩ := half_bundle_price_sparse_transport f v hv.1
  have hrow (i) := (hy1 i).trans (hv.2.1 i)
  have hcol (j) := (hy2 j).trans (hv.2.2 j)
  have hbal : balance s y := ⟨hy,hrow,hcol⟩
  have hmax' (z) (hz : balance s z) : price f z ≤ price f y := (hmax z hz).trans hxy
  obtain ⟨a,b,hab,hcost⟩ := HalfMargin.dual s f y hbal hmax'
  refine ⟨y,a,b,hy,hrow,hcol,hmax' x ⟨hx,hr,hc⟩,hab,?_,peel⟩
  intro i j h
  by_contra hne
  have hle (i' j') : y i' j' * f i' j' ≤ y i' j' * (a i' + b j') :=
    mul_le_mul_of_nonneg_left (hab _ _) (hy _ _)
  have hlt : price f y < price (fun i j => a i+b j) y := by
    refine sum_lt_sum (fun i' _ => sum_le_sum (fun j' _ => hle i' j')) ⟨i,mem_univ _,?_⟩
    exact sum_lt_sum (fun j' _ => hle i j') ⟨j,mem_univ _,
      mul_lt_mul_of_pos_left (lt_of_le_of_ne (hab i j) hne) h⟩
  rw [accounting s y hbal] at hlt
  exact hlt.not_ge hcost
end

section
open Finset HalfTree HalfForest HalfMenus HalfReserve HalfBand
set_option maxHeartbeats 3000000

theorem half_bundle_price_full_middle
    {n m : ℕ} (b d W X : ℝ) (s : Fin n → ℝ) (f x : Fin n → Fin m → ℝ)
    (p q g h u v : Price m)
    (hb : 0 < b) (hd : 0 < d) (lo : 1/3 ≤ b+d) (up : b+d ≤ 7/15)
    (hf : ∀ i j, 0 ≤ f i j) (hx : ∀ i j, 0 ≤ x i j)
    (hr : ∀ i, ∑ j, x i j = s i) (hc : ∀ j, ∑ i, x i j = 2)
    (hs0 : ∀ i, 3 ≤ s i ∧ s i ≤ 4)
    (hdummy : ∀ i, s i = 2/(1-(b+d)) ∨ ∀ j, f i j = 0)
    (hX : revenue f x = 2/(1-(b+d)) * X)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hq : q ∈ Lottery ℝ (Bundle m))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hs : ∀ S, under g (u S) S) (ht : ∀ T, under h (v T) T)
    (hw : ∀ a A B, Disjoint A B → valid a → avoids a (A ∪ B) →
      score f a + g A + h B ≤ W) :
    6/7 * (X + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  obtain ⟨y,α,β,hy,hrow,hcol,hrev,hcost,heq,peel⟩ :=
    half_bundle_price_variable_dual s f x hx hr hc
  have shift : ∃ t : ℝ, (∀ i, t ≤ α i) ∧ (∀ j, 0 ≤ β j+t) := by
    rcases (univ : Finset (Fin n)).eq_empty_or_nonempty with e|e
    · refine ⟨0,fun i => False.elim (by simpa [e] using mem_univ i),?_⟩
      intro j
      have hh := hcol j
      rw [e,sum_empty] at hh
      norm_num at hh
    obtain ⟨i,_,hmin⟩ := exists_min_image univ α e
    refine ⟨α i,fun k => hmin k (mem_univ k),fun j => ?_⟩
    linarith only [hf i j,hcost i j]
  obtain ⟨t,low,nb⟩ := shift
  let A i := α i-t
  let B j := β j+t
  have na (i) : 0 ≤ A i := sub_nonneg.mpr (low i)
  have nn (j) : 0 ≤ B j := nb _
  have tight (i j) (hij : 0 < y i j) : A i+B j = f i j := by
    rw [heq i j hij]
    unfold A B
    ring
  have special (i) : (∑ j, y i j) = 2/(1-(b+d)) ∨
      A i = 0 ∧ ∀ j, 0 < y i j → B j = 0 := by
    rw [hrow]
    rcases hdummy i with e|e
    · exact Or.inl e
    right
    obtain ⟨j,_,hij⟩ := exists_ne_zero_of_sum_ne_zero
      (ne_of_eq_of_ne (hrow i) (show s i ≠ 0 by linarith only [(hs0 i).1]))
    have h : 0 < y i j := lt_of_le_of_ne (hy i j) (Ne.symm hij)
    refine ⟨by linarith only [na i,nn j,tight i j h,e j],?_⟩
    intro k h
    linarith only [na i,nn k,tight i k h,e k]
  obtain ⟨L,hcov,hleg,hpay⟩ := half_bundle_price_mixed_forest (b+d) y A B lo up hy na nn
    (fun i => by rw [hrow]; exact hs0 _) special hcol peel
  have legal' (p) (ht : p ∈ L) : aligned (fun i j => A i+B j = f i j) p := by
    obtain ⟨hi,h⟩ := hleg _ ht
    refine ⟨hi,?_⟩
    rcases p with ⟨j,p⟩
    cases p <;> simp only [legal] at h ⊢
    · exact ⟨(tight _ _ h.1),(tight _ _ h.2)⟩
    · exact ⟨(tight _ _ h.1),(tight _ _ h.2.1),(tight _ _ h.2.2.1),(tight _ _ h.2.2.2)⟩
    exact ⟨(tight _ _ h.1),(tight _ _ h.2.1),(tight _ _ h.2.2.1),
      (tight _ _ h.2.2.2.1),(tight _ _ h.2.2.2.2.1),(tight _ _ h.2.2.2.2.2)⟩
  refine half_bundle_price_marked_cover b d W X f p q g h u v A B L hcov na nn legal' ?_
    hb hd lo up hp hq hp' hq' hg0 hh0 hs ht hw
  let r := 2/(1-(b+d))
  have hmax : revenue f y = r*(∑ i, A i) + 2*(∑ j, B j) := by
    have eq : (∑ i, s i*A i) = r*(∑ i, A i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases special i with e|e
      · rw [hrow] at e
        exact congrArg (· * A i) e
      rw [e.1,mul_zero,mul_zero]
    rw [← eq,mul_sum,← HalfMargin.accounting s y ⟨hy,hrow,hcol⟩ A B]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases (hy i j).eq_or_lt with e|e
    · simp [← e]
    exact congrArg (y i j * ·) (tight i j e).symm
  have hrp : 0 < 1-(b+d) := by linarith
  have hscore : X ≤ (∑ i, A i)+(1-(b+d))*(∑ j, B j) := by
    apply le_of_mul_le_mul_left _ (show 0 < r from div_pos (by norm_num) hrp)
    rw [mul_add r,mul_left_comm r (1-(b+d)),← mul_assoc (1-(b+d)),
       show (1-(b+d))*r = 2 from mul_div_cancel₀ _ hrp.ne',← hmax]
    change revenue f x ≤ revenue f y at hrev
    rw [hX] at hrev
    exact hrev
  linarith only [hscore,hpay]
end

open Finset HalfMenus HalfReserve
set_option maxHeartbeats 3500000

theorem half_bundle_price_middle
    {n m : ℕ} (b d W : ℝ) (f x : Fin n → Fin m → ℝ)
    (p q g h u v : Finset (Fin m) → ℝ)
    (hb : 0 < b) (hd : 0 < d) (lo : 1/3 ≤ b + d) (up : b + d ≤ 7/15)
    (hf : ∀ i e, 0 ≤ f i e) (hx : ∀ i e, 0 ≤ x i e)
    (hr : ∀ i, (∑ e, x i e) ≤ 1)
    (hc : ∀ e, (∑ i, x i e) ≤ 1 - (b + d))
    (hp : p ∈ Lottery ℝ (Finset (Fin m))) (hq : q ∈ Lottery ℝ (Finset (Fin m)))
    (hp' : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hq' : ∀ e, (∑ S, if e ∈ S then q S else 0) ≤ d)
    (hg : Monotone g) (hh : Monotone h) (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hu : ∀ S, 0 ≤ u S) (hv : ∀ S, 0 ≤ v S)
    (hs : ∀ S A B, S ⊆ A ∪ B → u S ≤ g A ∨ u S ≤ g B)
    (ht : ∀ S A B, S ⊆ A ∪ B → v S ≤ h A ∨ v S ≤ h B)
    (hw : ∀ (a : Fin n → Option (Fin m)) (A B : Finset (Fin m)), Disjoint A B →
      (∀ i j e, a i = some e → a j = some e → i = j) →
      (∀ i e, e ∈ A ∪ B → a i ≠ some e) →
      (∑ i, (a i).elim 0 (f i)) + g A + h B ≤ W) :
    (6/7 : ℝ) *
      ((∑ i, ∑ e, x i e * f i e) + (∑ S, u S * p S) + (∑ S, v S * q S)) ≤ W := by
  classical
  let r := 2/(1-(b+d))
  have pos : 0 < 1-(b+d) := by linarith
  have bound1 : 3 ≤ r := (le_div_iff₀ pos).mpr (by linarith)
  have bound2 : r ≤ 4 := (div_le_iff₀ pos).mpr (by linarith)
  have col (e) : r*(∑ i, x i e) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (hc e) (show 0 ≤ r by linarith)).trans ?_
    exact (div_mul_cancel₀ _ pos.ne').le
  let J := (Fin n × Fin 2) ⊕ Fin m
  let K := Fin m ⊕ (Fin n × Fin 5)
  let N := Fintype.card (Fin n ⊕ J)
  let l := Fintype.card (Fin m ⊕ K)
  let σ : (Fin n ⊕ J) ≃ Fin N := Fintype.equivFin _
  let τ : (Fin m ⊕ K) ≃ Fin l := Fintype.equivFin _
  let t : Fin m ↪ Fin l := ⟨fun e => τ (.inl e),fun _ _ he => Sum.inl.inj (τ.injective he)⟩
  obtain ⟨s,F,X,hF,hX,hR,hC,hs0,hdummy,rev,he,hF1,hF2⟩ :=
    half_bundle_price_variable_pad f x r bound1 bound2 hf hx hr col
  let F' i e := F (σ.symm i) (τ.symm e)
  let X' i e := X (σ.symm i) (τ.symm e)
  let s' i := s (σ.symm i)
  have hR' (i) : ∑ e, X' i e = s' i := (Equiv.sum_comp τ.symm _).trans (hR _)
  have hC' (e) : ∑ i, X' i e = 2 :=
    (Equiv.sum_comp σ.symm (fun j => X j (τ.symm e))).trans (hC _)
  have rev' : revenue F' X' = r * revenue f x := by
    unfold revenue
    rw [rev]
    exact Fintype.sum_equiv σ.symm _ _ (fun i => Fintype.sum_equiv τ.symm _ _ (fun e => rfl))
  obtain ⟨hP,hP'⟩ := HalfCast.requests t p hb.le hp hp'
  obtain ⟨hQ,hQ'⟩ := HalfCast.requests t q hd.le hq hq'
  let pull := HalfCast.take t
  have he' : pull ∅ = ∅ := by simp [pull,HalfCast.take]
  have hw' (a : Fin N → Option (Fin l)) (A B : Bundle l) (hab : Disjoint A B) (ha : valid a)
      (hav : avoids a (A ∪ B)) : score F' a + (g ∘ pull) A + (h ∘ pull) B ≤ W := by
    obtain ⟨z,hz,hrev,hz'⟩ := HalfCast.transfer σ τ f F he hF1 hF2 a ha t (fun _ => rfl)
    have hd : Disjoint (pull A) (pull B) := disjoint_left.mpr fun e he he' =>
      disjoint_left.mp hab (mem_filter.mp he).2 (mem_filter.mp he').2
    have havo : avoids z (pull A ∪ pull B) := by
      intro i e he hz
      apply hav _ _ _ (hz' i e hz)
      simpa [pull,HalfCast.take] using he
    change score (fun i e => F (σ.symm i) (τ.symm e)) a + g (pull A) + h (pull B) ≤ W
    rw [← hrev]
    have eh (i) : worth f i (z i) = (z i).elim 0 (f i) := by cases z i <;> rfl
    simpa only [score,eh] using hw z _ _ hd hz havo
  have hdum (i) : s' i = r ∨ ∀ j, F' i j = 0 :=
    (hdummy (σ.symm i)).imp id fun hj j => hj (τ.symm j)
  have hall := half_bundle_price_full_middle b d W (revenue f x) s' F' X'  (HalfCast.push t p) (HalfCast.push t q)
    (g ∘ pull) (h ∘ pull) (u ∘ pull) (v ∘ pull) hb hd lo up (fun _ _ => hF _ _)
    (fun _ _ => hX _ _) hR' hC' (fun i => hs0 _) hdum rev' hP hQ hP' hQ' (by simp [he',hg0]) (by simp [he',hh0])
    (HalfCast.covers t g u hs) (HalfCast.covers t h v ht) hw'
  rw [HalfCast.lift_sum t p (u ∘ pull),HalfCast.lift_sum t q (v ∘ pull)] at hall
  simp only [Function.comp_apply,pull,HalfCast.back] at hall
  exact hall
