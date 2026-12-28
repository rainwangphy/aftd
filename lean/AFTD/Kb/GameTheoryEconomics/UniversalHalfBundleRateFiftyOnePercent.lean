import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRateIffAllocationPrices
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# universal_half_bundle_rate_fifty_one_percent

Topic: fair_division   Node: 65ec8c43fe0c

Provenance: original. Related work: OP-4146. Strengthens AFTD’s conditional 1/2 guarantee in the request setting motivated by arXiv:2612.31277, Lemma 3.1. Uses universal_half_bundle_rate_iff_allocation_prices. Adapts the unweighted reallocation test, bid comparisons and random coloring from the parallel OP-4106 campaign IN-3127 (mms_half_winners_improved), with weighted rewards, selection of priced labels, arbitrary entitlements and a randomized second cheap draw.

For any finite set of at least two agents and any finite set of goods, let values vanish on the empty set and be nonnegative, monotone and subadditive. Let positive entitlements sum to one. Each agent has a prescribed request lottery with each good requested with probability at most that agent's entitlement. There exists a joint lottery preserving all these distributions and giving disjoint subsets of the requests such that, conditional on any positive-probability request, that agent receives at least half its value with probability at least 51/100.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
namespace HalfRetry
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}

abbrev Bid (α : Type) (L : ℕ) := α → Fin (L+1)
abbrev Offer (α : Type) (L : ℕ) := Finset α × Bid α L

def fee (r t : ℝ) := t - min (r/6) t / 4

def takeSet (x y : Bid α L) := univ.filter fun e => y e < x e

def earn (f u : Finset α → ℝ) (x : Offer α L) (y : Bid α L) : ℝ :=
  if u x.1 ≤ f (takeSet x.2 y) then u x.1 else 0

def charge (f u : Finset α → ℝ) (l b : ℝ) (x : Offer α L) (y : Bid α L) : ℝ :=
  fee (u x.1) (l * cost x.2) - earn f u x y - b * (l * cost y)

end
end HalfRetry
namespace HalfRetry
open Finset

-- A sample costing less than r/6 gets a second cheap draw with probability 1/4.
-- Its expected extra cost is at most the discount on the original sample.
set_option maxHeartbeats 2000000 in
lemma cheap {X : Type} [Fintype X] (q c : X → ℝ) (q0 : ∀ x, 0 ≤ q x) (q1 : ∑ x, q x = 1)
    (r : ℝ) (hr : 0 ≤ r)
    (f : X → X → X → ℝ) (pair : ∀ x y, f x x y + f y y x ≤ 1)
    (le : ∀ x z y, f x z y ≤ f x x y)
    (tri : ∀ x y z, f x y z + f y z x + f z x y ≤ 1)
    (g : X → X → ℝ) (single : ∀ x, g x x ≤ c x - min (r/6) (c x) / 4)
    (double : ∀ x y, g x y ≤ c x + c y - min (r/6) (c x) / 4) :
    ∃ x y, (∑ z, q z * (r * f x y z)) + g x y ≤ (∑ z, q z * c z) + (15/32 : ℝ) * r := by
  classical
  let E (s : Finset X) (a : X → ℝ) := ∑ x ∈ s, q x * a x
  let M (s : Finset X) := ∑ x ∈ s, q x
  have mono (s : Finset X) {a b : X → ℝ} (h : ∀ x ∈ s, a x ≤ b x) : E s a ≤ E s b :=
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (q0 x)
  have strict (s : Finset X) (hs : 0 < M s) {a b : X → ℝ}
      (h : ∀ x ∈ s, a x < b x) : E s a < E s b := by
    obtain ⟨x,hx,hp⟩ : ∃ x ∈ s, 0 < q x := by
      by_contra! bad
      exact hs.not_ge (sum_nonpos bad)
    exact sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (h y hy).le (q0 y))
      ⟨x,hx,mul_lt_mul_of_pos_left (h x hx) hp⟩
  have add (s : Finset X) (a b : X → ℝ) :
      E s (fun x => a x + b x) = E s a + E s b := by simp only [E,mul_add,sum_add_distrib]
  have constE (s : Finset X) (z : ℝ) : E s (fun _ => z) = M s * z := by
    simp only [E,M,sum_mul]
  have scale (s : Finset X) (z : ℝ) (a : X → ℝ) :
      E s (fun x => z * a x) = z * E s a := by
    unfold E
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have swap (s t : Finset X) (a : X → X → ℝ) :
      E s (fun x => E t (fun y => a x y)) = E t (fun y => E s (fun x => a x y)) := by
    simp only [E,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
  let L (x y z : X) := r * f x y z
  let F (s t : Finset X) := E s (fun x => E t (L x x))
  have two (s t : Finset X) : F s t + F t s ≤ M s * (M t * r) := by
    unfold F
    rw [swap t s (fun x y => L x x y), ← add]
    calc
      _ ≤ E s (fun _ => E t (fun _ => r)) := by
        apply mono
        intro x _
        rw [← add]
        refine mono t fun y _ => ?_
        unfold L
        rw [← mul_add]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (pair x y) hr
      _ = _ := by simp only [constE]
  let S := univ.filter fun x => c x < r/6
  let U := Sᶜ
  let p := M S
  have p0 : 0 ≤ p := sum_nonneg fun x _ => q0 x
  have mu : M U = 1 - p := by
    have a : M S + M U = 1 := (sum_add_sum_compl S q).trans q1
    unfold p
    linarith only [a]
  have splitE (a : X → ℝ) : E S a + E U a = E univ a :=
    sum_add_sum_compl S (fun x => q x * a x)
  let T := E univ c + (15/32 : ℝ) * r
  by_contra! no
  have fail (x y : X) : T < E S (L x y) + E U (L x y) + g x y := by
    rw [splitE]
    exact no x y
  have high (x : X) (hx : x ∈ U) :
      T + r/24 < E S (L x x) + E U (L x x) + c x := by
    have h : r/6 ≤ c x := le_of_not_gt fun e =>
      (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩)
    have a := single x
    rw [min_eq_left h] at a
    linarith only [a,fail x x]
  have boundU : M U * (T + r/24) ≤ F U S + F U U + E U c := by
    unfold F
    rw [← constE, ← add, ← add]
    exact mono U fun x hx => (high x hx).le
  have uu := two U U
  have us := two U S
  have cs : E S c + E U c = E univ c := splitE c
  rw [mu] at uu us boundU
  change F U S + F S U ≤ (1 - p) * (p * r) at us
  rcases p0.eq_or_lt with hz|hp
  · have zer (a : X → ℝ) : E S a = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have t : q x ≤ p := single_le_sum (f:=q) (fun y _ => q0 y) hx
      rw [le_antisymm (t.trans hz.ge) (q0 x), zero_mul]
    have mone : M U = 1 := by rw [mu,← hz]; ring
    have strong : M U * (T + r/24) < F U S + F U U + E U c := by
      unfold F
      rw [← constE, ← add, ← add]
      exact strict U (by rw [mone]; norm_num) high
    have z : F U S = 0 := by
      unfold F
      simp only [zer,constE,mul_zero]
    rw [mone,z] at strong
    rw [zer] at cs
    unfold T at strong
    rw [← hz] at uu
    linarith only [strong,cs,uu,hr]
  let R (a : X → X → X → ℝ) := E S (fun x => E S (fun y => E S (fun z => a x y z)))
  have cycle (a : X → X → X → ℝ) : R (fun x y z => a y z x) = R a := by
    unfold R
    rw [swap S S (fun x y => E S (fun z => a y z x))]
    exact congrArg (E S) (funext fun y => swap S S (fun x z => a y z x))
  have three : 3 * R L ≤ p * (p * (p * r)) := by
    have h : E S (fun x => E S (fun y => E S (fun z => L x y z + L y z x + L z x y))) ≤
        E S (fun _ => E S (fun _ => E S (fun _ => r))) := by
      refine mono S fun x _ => mono S fun y _ => mono S fun z _ => ?_
      unfold L
      rw [← mul_add, ← mul_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (tri x y z) hr
    simp only [add,constE] at h
    change R L + R (fun x y z => L y z x) + R (fun x y z => L z x y) ≤ p * (p * (p * r)) at h
    rw [cycle (fun x y z => L y z x),cycle L] at h
    linarith only [h]
  have low (x y : X) (hx : x ∈ S) :
      4*T < E S (L x y) + (3*E S (L x x) + 4*E U (L x x) + 3*c x) + c y := by
    have m : E U (L x y) ≤ E U (L x x) :=
      mono U fun z _ => mul_le_mul_of_nonneg_left (le x y z) hr
    have a := single x
    have b := double x y
    have h : c x ≤ r/6 := (mem_filter.mp hx).2.le
    rw [min_eq_right h] at a b
    linarith only [m,a,b,fail x x,fail x y]
  have boundS : E S (fun _ => M S * (4*T)) <
      E S (fun x => E S (fun y => E S (L x y)) +
        M S * (3*E S (L x x) + 4*E U (L x x) + 3*c x) + E S c) := by
    refine strict S hp fun x hx => ?_
    rw [← constE, ← constE, ← add, ← add]
    exact strict S hp fun y _ => low x y hx
  rw [constE,add,add,scale,add,add,scale,scale,scale,constE] at boundS
  change p * (p * (4*T)) < R L + p * (3*F S S + 4*F S U + 3*E S c) + p*E S c at boundS
  have d : 4*p*T < p*p*r/3 + (3*F S S + 4*F S U + 4*E S c) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [boundS,three]
  have ss : F S S + F S S ≤ p * (p * r) := two S S
  unfold T at d boundU
  linarith only [d,boundU,uu,us,ss,cs,mul_nonneg (sq_nonneg (p - 1/2)) hr]
end HalfRetry
namespace HalfRetry
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}
def bidOn (C : Finset α) (x y : Bid α L) : Bid α L := fun e =>
  if e ∈ C then ⟨min L (max (x e).val (y e).val + 1), by omega⟩ else 0

def priceOn (C : Finset α) (x : Bid α L) : ℝ := ∑ e ∈ C, ((x e).val : ℝ)

def fail (W : Finset α → Prop) (C : Finset α) (x y z : Bid α L) :=
  ind (¬W (C.filter fun e => z e ≤ max (x e) (y e)))

lemma loss_pair {W : Finset α → Prop} {C : Finset α}
    (mono : ∀ S T, S ⊆ T → W S → W T)
    (cut : ∀ S, W (C ∩ S) ∨ W (C \ S)) (x y z t : Bid α L) :
    fail W C x y z + fail W C z t x ≤ 1 := by
  let U := C.filter fun e => z e ≤ max (x e) (y e)
  have key : W U ∨ W (C.filter fun e => x e ≤ max (z e) (t e)) := by
    rcases cut U with h|h
    · exact Or.inl (mono _ _ inter_subset_right h)
    right
    refine mono _ _ ?_ h
    intro e he
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    refine mem_filter.mpr ⟨a,?_⟩
    exact le_trans (le_of_not_ge fun hx => b (mem_filter.mpr ⟨a,hx.trans (le_max_left _ _)⟩))
      (le_max_left _ _)
  unfold U at key
  unfold fail ind
  split_ifs <;> norm_num1
  all_goals tauto

lemma swap_fail (W : Finset α → Prop) (C : Finset α) (x y z : Bid α L) :
    fail W C y x z = fail W C x y z := by simp [fail,max_comm]

lemma loss_three {W : Finset α → Prop} {C : Finset α}
    (mono : ∀ S T, S ⊆ T → W S → W T)
    (cut : ∀ S, W (C ∩ S) ∨ W (C \ S)) (x y z : Bid α L) :
    fail W C x y z + fail W C y z x + fail W C z x y ≤ 1 := by
  have a := loss_pair mono cut x y z y
  have b := loss_pair mono cut y z x z
  have c := loss_pair mono cut z x y x
  rw [swap_fail W C y z x] at a
  rw [swap_fail W C z x y] at b
  rw [swap_fail W C x y z] at c
  unfold fail ind at a b c ⊢
  split_ifs at * <;> norm_num at *

lemma price_bound (C : Finset α) (x y : Bid α L) :
    cost (bidOn C x y) ≤ priceOn C x + priceOn C y + Fintype.card α ∧
    cost (bidOn C x x) ≤ priceOn C x + Fintype.card α := by
  have onlyC (y : Bid α L) : cost (bidOn C x y) = ∑ e ∈ C, ((bidOn C x y e).val : ℝ) := by
    symm
    exact sum_subset (subset_univ _) fun e _ he => by simp [bidOn, he]
  have ec : (∑ _e ∈ C, (1:ℝ)) ≤ (Fintype.card α : ℝ) := by
    simpa using (show (C.card : ℝ) ≤ Fintype.card α by exact_mod_cast card_le_univ C)
  constructor
  · rw [onlyC]
    refine le_trans ?_ (add_le_add le_rfl ec)
    unfold priceOn
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    simp only [bidOn, if_pos he]
    exact_mod_cast (show min L (max (x e).val (y e).val + 1) ≤ (x e).val + (y e).val + 1 by omega)
  rw [onlyC]
  refine le_trans ?_ (add_le_add le_rfl ec)
  unfold priceOn
  rw [← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  simp only [bidOn, if_pos he]
  exact_mod_cast (show min L (max (x e).val (x e).val + 1) ≤ (x e).val + 1 by omega)

def safe (z : Bid α L) : Bid α L := if cost z < (L:ℝ) then z else 0

lemma compare {f u : Finset α → ℝ} (hf : Monotone f) (hu : ∀ S, 0 ≤ u S)
    (C : Finset α) {l b : ℝ} (hl : 0 < l) (hb : 0 < b) (hL : u C ≤ b*(l*L))
    (x y z : Bid α L) :
    charge f u l b (C,bidOn C x y) z ≤
      u C * fail (fun A => u C ≤ f A) C x y (safe z) +
      fee (u C) (l * cost (bidOn C x y)) - u C - b * (l * cost (safe z)) := by
  simp only [charge, earn, safe]
  by_cases low : cost z < (L:ℝ)
  · rw [if_pos low]
    by_cases hit : u C ≤ f (C.filter fun e => z e ≤ max (x e) (y e))
    · have win : u C ≤ f (takeSet (bidOn C x y) z) := by
        refine hit.trans (hf ?_)
        intro e he
        obtain ⟨a,d⟩ := mem_filter.mp he
        have lt : (z e).val < L := by
          by_contra! hh
          have ht : (L:ℝ) ≤ cost z := (show (L:ℝ) ≤ (z e).val by exact_mod_cast hh).trans
            (single_le_sum (f:=fun e => ((z e).val : ℝ)) (fun _ _ => by positivity) (mem_univ e))
          exact low.not_ge ht
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [bidOn, if_pos a, Fin.lt_def]
        have hh : (z e).val ≤ max (x e).val (y e).val := by
          rcases le_max_iff.mp d with h|h
          · exact le_max_of_le_left h
          · exact le_max_of_le_right h
        omega
      simp only [if_pos win, fail, ind, if_neg (not_not.mpr hit),mul_zero,zero_add,le_refl]
    · have eq : fail (fun A => u C ≤ f A) C x y z = 1 := if_pos hit
      rw [eq]
      split <;> linarith [hu C]
  · rw [if_neg low, show cost (0 : Bid α L) = 0 by simp [cost]]
    have f0 : 0 ≤ u C * fail (fun A => u C ≤ f A) C x y 0 :=
      mul_nonneg (hu C) (ind_nonneg _)
    have hi := hL.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_of_not_gt low) hl.le) hb.le)
    split <;> linarith only [hi,f0,hu C]

lemma price_load {b : ℝ} {p : Finset α → ℝ}
    (load : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) (z : Bid α L) :
    (∑ C, p C * priceOn C z) ≤ b * cost z := by
  have rewriteC (C : Finset α) : p C * priceOn C z =
      ∑ e, (if e ∈ C then p C else 0) * ((z e).val : ℝ) := by
    simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,univ_inter, priceOn, mul_sum]
  simp only [rewriteC]
  rw [sum_comm]
  unfold cost
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (load e) (by positivity)

lemma strategy (f u p : Finset α → ℝ) (hf : Monotone f) (hu : ∀ S, 0 ≤ u S)
    (cover : ∀ S A B, S ⊆ A ∪ B → u S ≤ f A ∨ u S ≤ f B)
    (hp : p ∈ Lottery ℝ (Finset α)) {l b : ℝ} (hl : 0 < l) (hb : 0 < b)
    (hL : ∀ C, u C ≤ b*(l*L)) (load : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b) :
    ∃ P : Offer α L → ℝ, (∀ a, 0 ≤ P a) ∧ (∑ a, P a)=1 ∧
      ∀ y : Bid α L, ∑ x, P x * charge f u l b x y ≤
        l * Fintype.card α - (17/32:ℝ)*(∑ C, u C * p C) := by
  classical
  obtain ⟨P,q,v,P0,P1,q0,q1,hP,hq⟩ := Minimax.minimax
    (fun (x : Offer α L) (y : Bid α L) => -charge f u l b x y)
  let D := ∑ z, q z * (b * (l * cost (safe z)))
  let R (C : Finset α) := ∑ z, q z * (l * priceOn C (safe z))
  have cap : (∑ C, p C * R C) ≤ D := by
    unfold R D
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    calc
      _ = q z * (l * ∑ C, p C * priceOn C (safe z)) := by
        simp only [mul_sum]
        exact sum_congr rfl fun C _ => by ring
      _ ≤ q z * (l * (b * cost (safe z))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (price_load load (safe z)) hl.le) (q0 z)
      _ = _ := by ring
  have reply (C : Finset α) : -v ≤ l * Fintype.card α - (17/32:ℝ)*u C + R C - D := by
    let W (A : Finset α) := u C ≤ f A
    have mono : ∀ S T, S ⊆ T → W S → W T := fun _ _ sub hw => le_trans hw (hf sub)
    have cut : ∀ S, W (C ∩ S) ∨ W (C \ S) := by
      intro S
      apply cover
      intro e he
      by_cases h : e ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨he,h⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
    let g (x y : Bid α L) := fee (u C) (l * cost (bidOn C (safe x) (safe y))) -
      l * Fintype.card α
    obtain ⟨a,d,had⟩ := cheap q (fun x => l * priceOn C (safe x)) q0 q1 (u C) (hu C)
      (fun x y z => fail W C (safe x) (safe y) (safe z))
      (fun x y => loss_pair mono cut (safe x) (safe x) (safe y) (safe y))
      (fun x z y => by
        apply ind_le
        intro h hw
        refine h (mono _ _ ?_ hw)
        intro e he
        obtain ⟨a,d⟩ := mem_filter.mp he
        rw [max_self] at d
        exact mem_filter.mpr ⟨a,d.trans (le_max_left _ _)⟩)
      (fun x y z => loss_three mono cut (safe x) (safe y) (safe z)) g
      (fun x => by
        have he := mul_le_mul_of_nonneg_left (price_bound C (safe x) (safe x)).2 hl.le
        have nn : 0 ≤ l * Fintype.card α := by positivity
        unfold g fee
        simp only [min_def]
        split_ifs <;> linarith)
      (fun x y => by
        have he := mul_le_mul_of_nonneg_left (price_bound C (safe x) (safe y)).1 hl.le
        have nn : 0 ≤ l * Fintype.card α := by positivity
        have pp : 0 ≤ l * priceOn C (safe y) :=
          mul_nonneg hl.le (sum_nonneg fun _ _ => by positivity)
        unfold g fee
        simp only [min_def]
        split_ifs <;> linarith)
    let x := bidOn C (safe a) (safe d)
    have hi := hq (C,x)
    simp only [neg_mul,sum_neg_distrib] at hi
    have cmp : (∑ z, charge f u l b (C,x) z * q z) ≤
        (∑ z, q z * (u C * fail W C (safe a) (safe d) (safe z))) +
          fee (u C) (l * cost x) - u C - D := by
      calc
        _ ≤ ∑ z, q z * (u C * fail W C (safe a) (safe d) (safe z) +
            fee (u C) (l * cost x) - u C - b * (l * cost (safe z))) := by
          refine sum_le_sum fun z _ => ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (compare hf hu C hl hb (hL C) (safe a) (safe d) z) (q0 z)
        _ = _ := by
          simp only [D,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,q1,one_mul]
    change (∑ z, q z * (u C * fail W C (safe a) (safe d) (safe z))) +
      (fee (u C) (l * cost x) - l * Fintype.card α) ≤ R C + (15/32:ℝ) * u C at had
    linarith only [hi,cmp,had]
  refine ⟨P,P0,P1,fun y => ?_⟩
  have lo := hP y
  simp only [mul_neg,sum_neg_distrib] at lo
  have avg := sum_le_sum (s:=univ) (fun C _ => mul_le_mul_of_nonneg_right (reply C) (hp.1 C))
  simp only [sub_mul,add_mul,← mul_sum,sum_sub_distrib,sum_add_distrib,hp.2,mul_one,
    mul_assoc (17/32:ℝ), mul_comm (R _) (p _)] at avg
  linarith only [avg,lo,cap]

end
end HalfRetry

namespace HalfRetry
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}
variable (f u : Fin n → Finset α → ℝ)

def peak (x : Fin n → Offer α L) (B : Finset (Fin n)) : Bid α L := fun e =>
  B.sup fun j => (x j).2 e

def board (x : Fin n → Offer α L) (B : Finset (Fin n)) (j : Fin n) : Finset α :=
  takeSet (x j).2 (peak x (B.erase j))

def still (x : Fin n → Offer α L) (i : Fin n) : Finset (Fin n) :=
  (univ.erase i).filter fun j => u j (x j).1 ≤ f j (board x (univ.erase i) j)

def table (A : Finset (Fin n)) (x : Fin n → Offer α L) (i : Fin n) :=
  (univ.erase i).filter fun j => i ∈ A ∨ j ∉ A ∨ j ∈ still f u x i

def against (A : Finset (Fin n)) (x : Fin n → Offer α L) (i : Fin n) : Bid α L :=
  peak x (table f u A x i)

def gets (A : Finset (Fin n)) (x : Fin n → Offer α L) (i : Fin n) :=
  takeSet (x i).2 (against f u A x i)

lemma peak_update (x : Fin n → Offer α L) (i) (y : Offer α L)
    (B : Finset (Fin n)) (hi : i ∉ B) :
    peak (Function.update x i y) B = peak x B := by
  funext e
  exact Finset.sup_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

lemma stable (A : Finset (Fin n)) (x : Fin n → Offer α L) (i) (y : Offer α L) :
    against f u A (Function.update x i y) i = against f u A x i := by
  have he : still f u (Function.update x i y) i = still f u x i := by
    refine filter_congr fun j hj => ?_
    unfold board
    rw [Function.update_of_ne (ne_of_mem_erase hj), peak_update x i y _ (by simp)]
  unfold against table
  rw [he]
  apply peak_update
  simp

lemma boards (x : Fin n → Offer α L) (B : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) :
    Disjoint (board x B i) (board x B j) := by
  refine disjoint_left.mpr fun e a b => ?_
  have s := (mem_filter.mp a).2
  have t := (mem_filter.mp b).2
  exact (lt_of_le_of_lt (le_sup (f:=fun k => (x k).2 e) (mem_erase.mpr ⟨ne.symm,hj⟩)) s).not_ge
    (lt_of_le_of_lt (le_sup (f:=fun k => (x k).2 e) (mem_erase.mpr ⟨ne,hi⟩)) t).le

lemma respects (hf : ∀ i, Monotone (f i))
    (A : Finset (Fin n)) (x : Fin n → Offer α L) {i j : Fin n}
    (ne : i ≠ j) (hj : u j (x j).1 ≤ f j (gets f u A x j)) :
    j ∈ table f u A x i := by
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,?_⟩
  by_cases ja : j ∈ A
  · right; right
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,hj.trans (hf j ?_)⟩
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ (mem_filter.mp he).2⟩
    apply Finset.sup_le
    intro k hk
    apply le_sup (f:=fun k => (x k).2 e)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_erase hk,mem_univ _⟩,.inl ja⟩
  exact Or.inr (Or.inl ja)

lemma winner_bound (x : Fin n → Offer α L) (B : Finset (Fin n)) (S : Fin n → Finset α)
    (hwin : ∀ i ∈ B, u i (x i).1 ≤ f i (S i))
    (hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (S i) (S j))
    {K : ℝ} (hf0 : ∀ i, f i ∅ = 0)
    (cap : ∀ X : Fin n → Finset α, (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
      (∑ i, f i (X i)) ≤ K) :
    (∑ i, if i ∈ B then u i (x i).1 else 0) ≤ K := by
  let X := fun i => if i ∈ B then S i else ∅
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j ne
    by_cases hi : i ∈ B
    · by_cases hj : j ∈ B
      · simpa only [X,if_pos hi,if_pos hj] using hd i hi j hj ne
      · simp [X,hj]
    · simp [X,hi]
  refine le_trans (sum_le_sum fun i _ => ?_) (cap X hX)
  by_cases hi : i ∈ B
  · simpa only [X,if_pos hi] using hwin i hi
  · simp [X,hi,hf0]

lemma earn_bound (A : Finset (Fin n)) (x : Fin n → Offer α L)
    {K : ℝ} (hf : ∀ i, Monotone (f i)) (hf0 : ∀ i, f i ∅ = 0)
    (cap : ∀ X : Fin n → Finset α, (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
      (∑ i, f i (X i)) ≤ K) :
    (∑ i, earn (f i) (u i) (x i) (against f u A x i)) ≤ K := by
  let B := univ.filter fun i => u i (x i).1 ≤ f i (gets f u A x i)
  have hd : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (gets f u A x i) (gets f u A x j) := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun e a b => ?_
    have s := respects f u hf A x ne (mem_filter.mp hj).2
    have t := respects f u hf A x ne.symm (mem_filter.mp hi).2
    exact (lt_of_le_of_lt (le_sup (f:=fun k => (x k).2 e) s) (mem_filter.mp a).2).not_ge
      (lt_of_le_of_lt (le_sup (f:=fun k => (x k).2 e) t) (mem_filter.mp b).2).le
  refine le_trans ?_ (winner_bound f u x B (gets f u A x)
    (fun i hi => (mem_filter.mp hi).2) hd hf0 cap)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : u i (x i).1 ≤ f i (gets f u A x i)
  · have h : i ∈ B := mem_filter.mpr ⟨mem_univ _,hi⟩
    unfold gets at hi
    rw [if_pos h,earn,if_pos hi]
  · have h : i ∉ B := fun a => hi (mem_filter.mp a).2
    unfold gets at hi
    rw [if_neg h,earn,if_neg hi]

def unitBid (l : ℝ) (x : Fin n → Offer α L) (j : Fin n) :=
  min (u j (x j).1 / 6) (l * cost (x j).2)

def rawCredit (l : ℝ) (x : Fin n → Offer α L) (i j : Fin n) : ℝ :=
  if j = i ∨ j ∈ still f u x i then 0 else unitBid u l x j

def credit (b : Fin n → ℝ) (l : ℝ) (x : Fin n → Offer α L) (i j : Fin n) : ℝ :=
  -(b i * rawCredit f u l x i j)

lemma diag (b : Fin n → ℝ) (l : ℝ) (x : Fin n → Offer α L) (i : Fin n) :
    credit f u b l x i i = 0 := by
  simp [credit,rawCredit]

lemma per_row (x : Fin n → Offer α L) (i : Fin n) (l : ℝ)
    {K : ℝ} (hu : ∀ j S, 0 ≤ u j S) (hf0 : ∀ j, f j ∅ = 0)
    (cap : ∀ X : Fin n → Finset α, (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
      (∑ i, f i (X i)) ≤ K) :
    (∑ j, unitBid u l x j) ≤ (∑ j, rawCredit f u l x i j) + l * cost (x i).2 + K / 6 := by
  have bound : (∑ j, if j ∈ still f u x i then u j (x j).1 else 0) ≤ K := by
    refine winner_bound f u x _ (board x (univ.erase i))
      (fun _ h => (mem_filter.mp h).2) ?_ hf0 cap
    exact fun _ h _ h' => boards x _ (mem_filter.mp h).1 (mem_filter.mp h').1
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right bound (by norm_num : (0:ℝ) ≤ 6)))
  rw [show l * cost (x i).2 = ∑ j, if j = i then l * cost (x j).2 else 0 by simp,
      sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = i
  · subst j
    simp only [rawCredit, true_or, if_true, zero_add]
    apply le_add_of_le_of_nonneg (min_le_right _ _)
    exact div_nonneg (by split <;> first | exact hu _ _ | exact le_rfl) (by norm_num)
  by_cases h : j ∈ still f u x i
  · simpa [rawCredit,e,h,unitBid] using (min_le_left (u j (x j).1 / 6) (l * cost (x j).2))
  simp [rawCredit,e,h]

lemma per_test (A : Finset (Fin n)) (x : Fin n → Offer α L) (i : Fin n)
    {l : ℝ} (hl : 0 < l) :
    l * cost (against f u A x i) + l * cost (x i).2 +
        (if i ∈ Aᶜ then ∑ j ∈ A, rawCredit f u l x i j else 0) ≤ ∑ j, l * cost (x j).2 := by
  let B := table f u A x i
  have upper : cost (against f u A x i) ≤ ∑ j ∈ B, cost (x j).2 := by
    unfold cost
    rw [sum_comm (s:=B)]
    refine sum_le_sum fun e _ => ?_
    have p : (B.sup fun j => (x j).2 e).val ≤ ∑ j ∈ B, ((x j).2 e).val := by
      by_cases h : B.Nonempty
      · obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup B h (fun j => (x j).2 e)
        rw [eq]
        exact single_le_sum (f:=fun j => ((x j).2 e).val) (fun _ _ => Nat.zero_le _) hj
      rw [not_nonempty_iff_eq_empty.mp h, sup_empty, sum_empty]
      exact le_rfl
    change ((B.sup fun j => (x j).2 e).val : ℝ) ≤ _
    exact_mod_cast p
  have s : l * cost (against f u A x i) ≤ ∑ j, if j ∈ B then l * cost (x j).2 else 0 := by
    simpa [← sum_filter, ← mul_sum] using mul_le_mul_of_nonneg_left upper hl.le
  refine le_trans (add_le_add (add_le_add s le_rfl) le_rfl) ?_
  rw [show l * cost (x i).2 = ∑ j, if j = i then l * cost (x j).2 else 0 by simp,
    show (if i ∈ Aᶜ then ∑ j ∈ A, rawCredit f u l x i j else 0) =
      ∑ j, if i ∈ Aᶜ ∧ j ∈ A then rawCredit f u l x i j else 0 by
      by_cases hi : i ∈ Aᶜ <;> simp [hi],
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn := mul_nonneg hl.le (cost_nonneg (x j).2)
  by_cases e : j = i
  · subst j
    simp [B,table]
  by_cases h : i ∈ Aᶜ ∧ j ∈ A
  · have ni := mem_compl.mp h.1
    by_cases ha : j ∈ still f u x i
    · simp [B,table,rawCredit,e,ni,h.2,ha]
    · simpa [B,table,rawCredit,e,ni,h.2,ha,unitBid] using
        (min_le_right (u j (x j).1 / 6) (l * cost (x j).2))
  simp only [if_neg h, if_neg e,add_zero]
  split <;> first | exact nn | exact le_rfl

lemma tally (b : Fin n → ℝ) (l : ℝ) (A : Finset (Fin n)) (x : Fin n → Offer α L)
    {K : ℝ} (hl : 0 < l) (hb : ∀ i, 0 < b i) (hs : (∑ i, b i) = 1)
    (hu : ∀ i S, 0 ≤ u i S) (hf : ∀ i, Monotone (f i)) (hf0 : ∀ i, f i ∅ = 0)
    (cap : ∀ X : Fin n → Finset α, (∀ i j, i ≠ j → Disjoint (X i) (X j)) →
      (∑ i, f i (X i)) ≤ K) :
    -(25/24:ℝ)*K + (∑ i, ∑ j, credit f u b l x i j)/4 ≤
      (∑ i, charge (f i) (u i) l (b i) (x i) (against f u A x i)) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, credit f u b l x i j) := by
  have row (i) : b i * (∑ j, unitBid u l x j) ≤
      -(∑ j, credit f u b l x i j) + b i * (l * cost (x i).2) + b i * (K/6) := by
    simpa only [mul_add,credit,sum_neg_distrib,neg_neg,← mul_sum] using
      mul_le_mul_of_nonneg_left (per_row f u x i l hu hf0 cap) (hb i).le
  have test (i) : b i * (l * cost (against f u A x i)) + b i * (l * cost (x i).2) -
      (if i ∈ Aᶜ then ∑ j ∈ A, credit f u b l x i j else 0) ≤
      b i * (∑ j, l * cost (x j).2) := by
    have h := mul_le_mul_of_nonneg_left (per_test f u A x i hl) (hb i).le
    by_cases hi : i ∈ Aᶜ <;>
      simpa only [hi,if_true,if_false,credit,sum_neg_distrib,sub_neg_eq_add,← mul_sum,
        mul_add,mul_zero,add_zero,sub_zero] using h
  have rows := sum_le_sum (s:=univ) (fun i _ => row i)
  have tests := sum_le_sum (s:=univ) (fun i _ => test i)
  simp only [sum_add_distrib,sum_neg_distrib,← sum_mul,hs,one_mul] at rows
  simp only [sum_add_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← sum_mul,hs,one_mul] at tests
  have nn : 0 ≤ ∑ i, b i * (l * cost (x i).2) :=
    sum_nonneg fun i _ => mul_nonneg (hb i).le (mul_nonneg hl.le (cost_nonneg _))
  have ct := earn_bound f u A x hf hf0 cap
  simp only [charge,fee,sum_sub_distrib,← sum_div]
  unfold unitBid at rows
  linarith only [tests,rows,nn,ct]

end
end HalfRetry
namespace HalfRetry
open Finset

lemma color {n : ℕ} (F : Finset (Fin n) → ℝ) (u : Fin n → Fin n → ℝ)
    (h : ∀ A : Finset (Fin n), F A ≤ ∑ i ∈ Aᶜ, ∑ j ∈ A, u i j)
    (diag : ∀ i, u i i = 0) : ∃ A, F A ≤ (∑ i, ∑ j, u i j) / 4 := by
  classical
  let A (x : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => x i = true
  let g (i j : Fin n) (x : Fin n → Bool) : ℝ :=
    if x i = true then 0 else if x j = true then u i j else 0
  let T (i : Fin n) (x : Fin n → Bool) := Function.update x i (!(x i))
  have inv (i : Fin n) : Function.Involutive (T i) := by
    intro x
    simp [T]
  have flip (i : Fin n) (f : (Fin n → Bool) → ℝ) :
      ∑ x, f (T i x) = ∑ x, f x :=
    Equiv.sum_comp (inv i).toPerm f
  have pair (i j : Fin n) :
      (∑ x, g i j x) = ∑ _x : Fin n → Bool, u i j / 4 := by
    have four (x : Fin n → Bool) :
        g i j x + g i j (T i x) + g i j (T j x) + g i j (T i (T j x)) = u i j := by
      by_cases e : i = j
      · subst j
        simp [g, diag]
      · cases hi : x i <;> cases hj : x j <;>
          simp [g, T, Function.update_of_ne e, Function.update_of_ne (Ne.symm e), hi, hj]
    have eq := sum_congr (rfl : (univ : Finset (Fin n → Bool)) = univ)
      (fun x _ => four x)
    simp only [sum_add_distrib] at eq
    rw [flip i (g i j), flip j (g i j), flip j (fun x => g i j (T i x)), flip i (g i j)] at eq
    rw [← sum_div]
    linarith
  have bound (x : Fin n → Bool) : F (A x) ≤ ∑ i, ∑ j, g i j x := by
    refine (h (A x)).trans (le_of_eq ?_)
    have ac : (A x)ᶜ = univ.filter fun i => ¬ x i = true := by
      ext i
      simp [A]
    rw [ac, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : x i = true
    · simp [hi, g]
    · simp [hi, g, A, sum_filter]
  by_contra! no
  have strict : (∑ _x : Fin n → Bool, (∑ i, ∑ j, u i j) / 4) <
      ∑ x : Fin n → Bool, ∑ i, ∑ j, g i j x :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ => (no (A x)).trans_le (bound x)
  apply (ne_of_lt strict)
  simp only [sum_div]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => (pair i j).symm

end HalfRetry

namespace HalfRetry
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}
lemma choose_color {X : Type} [Fintype X] (p : X → ℝ)
    (u : X → Fin n → Fin n → ℝ) (diag : ∀ x i, u x i i = 0) :
    ∃ A : Finset (Fin n), (∑ x, p x * ((∑ i, ∑ j, u x i j)/4)) ≥
      ∑ x, p x * ∑ i ∈ Aᶜ, ∑ j ∈ A, u x i j := by
  let v i j := ∑ x, p x * u x i j
  obtain ⟨A,h⟩ := color (fun A => ∑ i ∈ Aᶜ, ∑ j ∈ A, v i j)
    (fun i j => v i j) (fun _ => le_rfl) (fun i => by simp [v,diag])
  have eq (S T : Finset (Fin n)) : (∑ x, p x * ∑ i ∈ S, ∑ j ∈ T, u x i j) =
      ∑ i ∈ S, ∑ j ∈ T, v i j := by
    simp only [mul_sum,v]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  refine ⟨A,?_⟩
  simp only [← mul_div_assoc, ← sum_div, eq]
  linarith only [h]

lemma lower (b : Fin n → ℝ) (p f u : Fin n → Finset α → ℝ)
    (hb : ∀ i, 0 < b i) (hs : (∑ i, b i) = 1)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset α))
    (load : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (hf : ∀ i, Monotone (f i)) (hf0 : ∀ i, f i ∅ = 0)
    (hu : ∀ i S, 0 ≤ u i S)
    (cover : ∀ i S A B, S ⊆ A ∪ B → u i S ≤ f i A ∨ u i S ≤ f i B)
    {K : ℝ} (cap : ∀ X : Fin n → Finset α,
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) → (∑ i, f i (X i)) ≤ K)
    {l : ℝ} (hl : 0 < l) :
    -(25/24:ℝ)*K ≤ n * (l * Fintype.card α) - (17/32:ℝ)*(∑ i, ∑ C, u i C * p i C) := by
  let req (a : Fin n × Finset α) := u a.1 a.2 / (b a.1 * l)
  obtain ⟨M,hM⟩ := (Set.finite_range req).bddAbove
  obtain ⟨L,hL⟩ := exists_nat_gt M
  have large (i : Fin n) (C : Finset α) : u i C ≤ b i * (l * L) := by
    have pos := mul_pos (hb i) hl
    have le : u i C / (b i * l) ≤ L := (hM (Set.mem_range_self (f:=req) (i,C))).trans hL.le
    exact ((div_le_iff₀ pos).mp le).trans_eq (by ring)
  choose P P0 P1 hP using fun i => strategy (f i) (u i) (p i) (hf i) (hu i)
    (cover i) (hp i) hl (hb i) (large i) (load i)
  let w (x : Fin n → Offer α L) := ∏ i, P i (x i)
  obtain ⟨A,hA⟩ := choose_color w (credit f u b l) (diag f u b l)
  have hi : (∑ x, w x * ∑ i, charge (f i) (u i) l (b i) (x i) (against f u A x i)) ≤
      n * (l * Fintype.card α) - (17/32:ℝ)*(∑ i, ∑ C, u i C * p i C) := by
    have test (i : Fin n) :
        (∑ x, w x * charge (f i) (u i) l (b i) (x i) (against f u A x i)) ≤
          l * Fintype.card α - (17/32:ℝ)*(∑ C, u i C * p i C) := by
      apply resample P P0 P1 i (fun x => charge (f i) (u i) l (b i) (x i) (against f u A x i))
      intro x
      simp only [Function.update_self, stable]
      exact hP i _
    conv_lhs => simp only [mul_sum]
    rw [sum_comm]
    simpa only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      using (sum_le_sum (s:=univ) (fun i _ => test i))
  have lo := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (tally f u b l A x hl hb hs hu hf hf0 cap)
      (show 0 ≤ w x from prod_nonneg fun i _ => P0 _ _)
  have e : ∑ x, w x = 1 := mass P P1
  simp only [mul_add, sum_add_distrib] at lo
  rw [← sum_mul,e,one_mul] at lo
  linarith only [hi,lo,hA]

end
end HalfRetry

theorem universal_half_bundle_rate_fifty_one_percent :
    universal_half_bundle_rate (51/100) := by
  classical
  apply (universal_half_bundle_rate_iff_allocation_prices _ (by norm_num) (by norm_num)).2
  intro n m hn b p f u hb hs hp load hf hf0 hu cover
  let ok (X : Fin n → Finset (Fin m)) := ∀ i j, i ≠ j → Disjoint (X i) (X j)
  let F (X : Fin n → Finset (Fin m)) := ∑ i, f i (X i)
  have ne : (Finset.univ.filter ok).Nonempty :=
    ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => by simp⟩⟩
  obtain ⟨X,hX,best⟩ := Finset.exists_max_image _ F ne
  refine ⟨X,(Finset.mem_filter.mp hX).2,?_⟩
  have cap : ∀ Y, ok Y → F Y ≤ F X :=
    fun Y hy => best Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
  let T := ∑ i, ∑ C, u i C * p i C
  change (51/100:ℝ) * T ≤ F X
  by_contra! bad
  let l := ((17/32:ℝ)*T - (25/24:ℝ)*F X) / ((n:ℝ)*m+1)
  have pos : 0 < (n:ℝ)*m+1 := by positivity
  have hl : 0 < l := div_pos (by linarith only [bad]) pos
  have eq : l * ((n:ℝ)*m+1) = (17/32:ℝ)*T - (25/24:ℝ)*F X := div_mul_cancel₀ _ pos.ne'
  have h := HalfRetry.lower b p f u hb hs hp load hf hf0 hu cover (K:=F X) cap hl
  rw [Fintype.card_fin] at h
  change -(25/24:ℝ)*F X ≤ n * (l * m) - (17/32:ℝ)*T at h
  linarith only [h,hl,eq]
