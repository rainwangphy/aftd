import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_half_winners_improved

Topic: fair_division   Node: 718266d47ec6

Provenance: original. Related work: OP-4106, IN-3127. For the 1/2 fraction of agents at half of the share see arXiv:2612.31277, Lemma 3.1 and Section 3.1. This proof discounts bids that can be discarded and takes a second sample on cheap classes. See state/campaigns/subadditive_half_mms_two_fold/reoffer.md.

For all natural numbers n and m with n positive, suppose each of n agents has a normalized monotone subadditive real valuation on subsets of the m goods. There is a complete allocation such that 388 times the number of agents receiving at least half of their own n-way maximin share is at least 195 times n.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 3000


open Finset
namespace MmsReoffer

set_option maxHeartbeats 1500000 in
lemma cheap {X : Type} [Fintype X] (q c : X → ℝ) (q0 : ∀ x, 0 ≤ q x) (q1 : ∑ x, q x = 1)
    (f : X → X → X → ℝ) (pair : ∀ x y, f x x y + f y y x ≤ 1)
    (le : ∀ x z y, f x z y ≤ f x x y)
    (tri : ∀ x y z, f x y z + f y z x + f z x y ≤ 1)
    (g : X → X → ℝ) (single : ∀ x, 1/24 ≤ c x → g x x ≤ c x - 1/96)
    (double : ∀ x y, c x < 1/24 → c y < 1/24 → g x y ≤ c x + 1/32) :
    ∃ x y, (∑ z, q z * f x y z) + g x y ≤ (∑ z, q z * c z) + (1/2 - 1/128 : ℝ) := by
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
  let F (s t : Finset X) := E s (fun x => E t (fun y => f x x y))
  have two (s t : Finset X) : F s t + F t s ≤ M s * M t := by
    unfold F
    rw [swap t s (fun x y => f x x y), ← add]
    calc
      _ ≤ E s (fun _ => E t (fun _ => 1)) := by
        apply mono
        intro x _
        rw [← add]
        exact mono t fun y _ => pair x y
      _ = _ := by simp only [constE,mul_one]
  let S := univ.filter fun x => c x < 1/24
  let U := Sᶜ
  let p := M S
  have p0 : 0 ≤ p := sum_nonneg fun x _ => q0 x
  have mu : M U = 1 - p := by
    have a : M S + M U = 1 := (sum_add_sum_compl S q).trans q1
    unfold p
    linarith only [a]
  have splitE (a : X → ℝ) : E S a + E U a = E univ a :=
    sum_add_sum_compl S (fun x => q x * a x)
  let T := E univ c + (1/2 - 1/128 : ℝ)
  by_contra! no
  have fail (x y : X) : T < E S (f x y) + E U (f x y) + g x y := by
    rw [splitE]
    exact no x y
  have high (x : X) (hx : x ∈ U) :
      T + 1/96 < E S (f x x) + E U (f x x) + c x := by
    have h : 1/24 ≤ c x := le_of_not_gt fun e =>
      (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩)
    linarith only [single x h,fail x x]
  have boundU : M U * (T + 1/96) ≤ F U S + F U U + E U c := by
    unfold F
    rw [← constE, ← add, ← add]
    exact mono U fun x hx => (high x hx).le
  have uu := two U U
  have us := two U S
  have cs : E S c + E U c = E univ c := splitE c
  rw [mu] at uu us boundU
  change F U S + F S U ≤ (1 - p) * p at us
  rcases p0.eq_or_lt with hz|hp
  · have zer (a : X → ℝ) : E S a = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have t : q x ≤ p := single_le_sum (f:=q) (fun y _ => q0 y) hx
      rw [le_antisymm (t.trans hz.ge) (q0 x), zero_mul]
    have mone : M U = 1 := by rw [mu,← hz]; ring
    have strong : M U * (T + 1/96) < F U S + F U U + E U c := by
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
    linarith only [strong,cs,uu]
  let R (a : X → X → X → ℝ) := E S (fun x => E S (fun y => E S (fun z => a x y z)))
  have cycle (a : X → X → X → ℝ) : R (fun x y z => a y z x) = R a := by
    unfold R
    rw [swap S S (fun x y => E S (fun z => a y z x))]
    exact congrArg (E S) (funext fun y => swap S S (fun x z => a y z x))
  have three : 3 * R f ≤ p * (p * p) := by
    have h : E S (fun x => E S (fun y => E S (fun z => f x y z + f y z x + f z x y))) ≤
        E S (fun _ => E S (fun _ => E S (fun _ => 1))) :=
      mono S fun x _ => mono S fun y _ => mono S fun z _ => tri x y z
    simp only [add,constE,mul_one] at h
    change R f + R (fun x y z => f y z x) + R (fun x y z => f z x y) ≤ p * (p * p) at h
    rw [cycle (fun x y z => f y z x),cycle f] at h
    linarith only [h]
  have low (x y : X) (hx : x ∈ S) (hy : y ∈ S) :
      T - 1/32 < E S (f x y) + (E U (f x x) + c x) := by
    have m : E U (f x y) ≤ E U (f x x) := mono U fun z _ => le x y z
    have t := double x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
    linarith only [m,t,fail x y]
  have boundS : E S (fun _ => M S * (T - 1/32)) <
      E S (fun x => E S (fun y => E S (f x y)) + M S * (E U (f x x) + c x)) := by
    refine strict S hp fun x hx => ?_
    rw [← constE, ← constE, ← add]
    exact strict S hp fun y hy => low x y hx hy
  rw [constE,add,scale,add] at boundS
  change p * (p * (T - 1/32)) < R f + p * (F S U + E S c) at boundS
  have d : p * (T - 1/32) < p * p / 3 + (F S U + E S c) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [boundS,three]
  unfold T at d boundU
  linarith only [d,boundU,uu,us,cs,sq_nonneg (p - 1/8)]

end MmsReoffer

namespace MmsReoffer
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

end MmsReoffer

namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}

abbrev Bid (α : Type) (L : ℕ) := α → Fin (L+1)

def fee (t : ℝ) := t - min (1/24) t / 4

def takeSet (x y : Bid α L) := univ.filter fun e => y e < x e

def charge (W : Finset α → Prop) (l : ℝ) (n : ℕ) (x y : Bid α L) :=
  ind (¬W (takeSet x y)) + fee (l * cost x) - l / n * cost y

def small (l : ℝ) (n : ℕ) (x : Bid α L) : Bid α L :=
  if l / n * cost x < 1 then x else 0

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

lemma compare {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T)
    (C : Finset α) {l : ℝ} (hl : 0 < l) (hL : 1 ≤ l / n * L)
    (x y z : Bid α L) :
    charge W l n (bidOn C x y) z ≤ fail W C x y (small l n z) +
      fee (l * cost (bidOn C x y)) - l / n * cost (small l n z) := by
  unfold charge small
  split
  next low =>
    refine sub_le_sub (add_le_add (ind_le ?_) le_rfl) le_rfl
    intro h hw
    refine h (mono _ _ ?_ hw)
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    have lt : (z e).val < L := by
      by_contra! hh
      have ht : (L:ℝ) ≤ cost z := (show (L:ℝ) ≤ (z e).val by exact_mod_cast hh).trans
        (single_le_sum (f:=fun e => ((z e).val : ℝ)) (fun _ _ => by positivity) (mem_univ e))
      exact low.not_ge (hL.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [bidOn, if_pos a, Fin.lt_def]
    have hh : (z e).val ≤ max (x e).val (y e).val := by
      rcases le_max_iff.mp b with h|h
      · exact le_max_of_le_left h
      · exact le_max_of_le_right h
    omega
  next high =>
    have f0 : 0 ≤ fail W C x y 0 := ind_nonneg _
    have h1 : ind (¬ W (takeSet (bidOn C x y) z)) ≤ 1 := by unfold ind; split <;> norm_num
    rw [show cost (0 : Bid α L) = 0 by simp [cost]]
    linarith only [f0,h1,le_of_not_gt high]


lemma strategy {l : ℝ} (hl : 0 < l) (hn : 0 < n) (hL : 1 ≤ l / n * L)
    {W : Finset α → Prop} {C : Fin n → Finset α}
    (mono : ∀ S T, S ⊆ T → W S → W T)
    (dis : Pairwise fun i j => Disjoint (C i) (C j))
    (cut : ∀ j S, W (C j ∩ S) ∨ W (C j \ S)) :
    ∃ p : Bid α L → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      ∀ y, ∑ a, p a * charge W l n a y ≤ 1/2 - 1/128 + l * Fintype.card α := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨p,q,v,p0,p1,q0,q1,hp,hq⟩ := Minimax.minimax
    (fun x y : Bid α L => -charge W l n x y)
  refine ⟨p,p0,p1,fun y => ?_⟩
  have lo := hp y
  simp only [mul_neg,sum_neg_distrib] at lo
  let s := small (L:=L) (α:=α) l n
  let P (j : Fin n) := ∑ z, q z * (l * priceOn (C j) (s z))
  obtain ⟨i,_,hi⟩ := exists_min_image univ P univ_nonempty
  have pc : P i ≤ ∑ z, q z * (l / n * cost (s z)) := by
    have h : (n:ℝ) * P i ≤ ∑ z, q z * (l * cost (s z)) := calc
      _ = ∑ _ : Fin n, P i := by simp
      _ ≤ ∑ j, P j := sum_le_sum hi
      _ ≤ _ := by
        unfold P
        rw [sum_comm]
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sum, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (q0 z)
        apply mul_le_mul_of_nonneg_left _ hl.le
        unfold priceOn
        rw [← sum_biUnion (fun i _ j _ hij => dis hij)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => by positivity
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    conv_rhs => rw [mul_sum]
    refine h.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    field_simp
  let g (x y : Bid α L) := fee (l * cost (bidOn (C i) (s x) (s y))) - l * Fintype.card α
  obtain ⟨a,b,hab⟩ := cheap q (fun x => l * priceOn (C i) (s x)) q0 q1
    (fun x y z => fail W (C i) (s x) (s y) (s z))
    (fun x y => loss_pair mono (cut i) (s x) (s x) (s y) (s y))
    (fun x z y => by
      apply ind_le
      intro h hw
      refine h (mono _ _ ?_ hw)
      intro e he
      obtain ⟨a,b⟩ := mem_filter.mp he
      rw [max_self] at b
      exact mem_filter.mpr ⟨a,b.trans (le_max_left _ _)⟩)
    (fun x y z => loss_three mono (cut i) (s x) (s y) (s z)) g
    (fun x hx => by
      have he := mul_le_mul_of_nonneg_left (price_bound (C i) (s x) (s x)).2 hl.le
      have nn : 0 ≤ l * Fintype.card α := by positivity
      unfold g fee
      rw [min_def]
      split <;> linarith)
    (fun x y hx hy => by
      have he := mul_le_mul_of_nonneg_left (price_bound (C i) (s x) (s y)).1 hl.le
      have nn : 0 ≤ l * Fintype.card α := by positivity
      have pp : 0 ≤ l * priceOn (C i) (s x) :=
        mul_nonneg hl.le (sum_nonneg fun _ _ => by positivity)
      unfold g fee
      rw [min_def]
      split <;> linarith)
  let x := bidOn (C i) (s a) (s b)
  have hi' := hq x
  simp only [neg_mul,sum_neg_distrib] at hi'
  have cmp : (∑ z, charge W l n x z * q z) ≤
      (∑ z, q z * fail W (C i) (s a) (s b) (s z)) + fee (l * cost x) -
        ∑ z, q z * (l / n * cost (s z)) := by
    calc
      _ ≤ ∑ z, q z * (fail W (C i) (s a) (s b) (s z) + fee (l * cost x) -
          l / n * cost (s z)) := by
        refine sum_le_sum fun z _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (compare mono (C i) hl hL (s a) (s b) z) (q0 z)
      _ = _ := by simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,q1,one_mul]
  change (∑ z, q z * fail W (C i) (s a) (s b) (s z)) +
    (fee (l * cost x) - l * Fintype.card α) ≤ P i + (1/2 - 1/128) at hab
  linarith only [lo,hi',cmp,hab,pc]


variable (W : Fin n → Finset α → Prop)

def peak (x : Fin n → Bid α L) (B : Finset (Fin n)) : Bid α L := fun e =>
  B.sup fun j => x j e

def board (x : Fin n → Bid α L) (B : Finset (Fin n)) (j : Fin n) : Finset α :=
  takeSet (x j) (peak x (B.erase j))

def still (x : Fin n → Bid α L) (i : Fin n) : Finset (Fin n) :=
  (univ.erase i).filter fun j => W j (board x (univ.erase i) j)

def table (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n) :=
  (univ.erase i).filter fun j => i ∈ A ∨ j ∉ A ∨ j ∈ still W x i

def against (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n) : Bid α L :=
  peak x (table W A x i)

def gets (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n) :=
  takeSet (x i) (against W A x i)

lemma peak_update (x : Fin n → Bid α L) (i) (b : Bid α L)
    (B : Finset (Fin n)) (hi : i ∉ B) :
    peak (Function.update x i b) B = peak x B := by
  funext e
  exact Finset.sup_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

lemma stable (A : Finset (Fin n)) (x : Fin n → Bid α L) (i) (b : Bid α L) :
    against W A (Function.update x i b) i = against W A x i := by
  have he : still W (Function.update x i b) i = still W x i := by
    refine filter_congr fun j hj => ?_
    unfold board
    rw [Function.update_of_ne (ne_of_mem_erase hj), peak_update x i b _ (by simp)]
  unfold against table
  rw [he]
  apply peak_update
  simp

lemma boards (x : Fin n → Bid α L) (B : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ B) (hj : j ∈ B) (ne : i ≠ j) :
    Disjoint (board x B i) (board x B j) := by
  refine disjoint_left.mpr fun e a b => ?_
  have u := (mem_filter.mp a).2
  have v := (mem_filter.mp b).2
  exact (lt_of_le_of_lt (le_sup (f:=fun k => x k e) (mem_erase.mpr ⟨ne.symm,hj⟩)) u).not_ge
    (lt_of_le_of_lt (le_sup (f:=fun k => x k e) (mem_erase.mpr ⟨ne,hi⟩)) v).le

lemma respects (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) {i j : Fin n}
    (ne : i ≠ j) (hj : W j (gets W A x j)) :
    j ∈ table W A x i := by
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,?_⟩
  by_cases ja : j ∈ A
  · right; right
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,mono j _ _ ?_ hj⟩
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ (mem_filter.mp he).2⟩
    apply Finset.sup_le
    intro k hk
    apply le_sup (f:=fun k => x k e)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne_of_mem_erase hk,mem_univ _⟩,.inl ja⟩
  exact Or.inr (Or.inl ja)

def AtMost (K : ℝ) : Prop :=
  ∀ (B : Finset (Fin n)) (S : Fin n → Finset α), (∀ i ∈ B, W i (S i)) →
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (S i) (S j)) → (B.card : ℝ) ≤ K

lemma count {K : ℝ} (cap : AtMost W K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) :
    (n:ℝ) - K ≤ ∑ i, ind (¬W i (gets W A x i)) := by
  let B := univ.filter fun i => W i (gets W A x i)
  have h : (B.card : ℝ) ≤ K := by
    refine cap B (gets W A x) (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi j hj ne
    refine disjoint_left.mpr fun e a b => ?_
    have u := respects W mono A x ne (mem_filter.mp hj).2
    have v := respects W mono A x ne.symm (mem_filter.mp hi).2
    exact (lt_of_le_of_lt (le_sup (f:=fun k => x k e) u) (mem_filter.mp a).2).not_ge
      (lt_of_le_of_lt (le_sup (f:=fun k => x k e) v) (mem_filter.mp b).2).le
  have tot : (∑ i, ind (¬W i (gets W A x i))) + (B.card : ℝ) = n := by
    rw [show (B.card : ℝ) = ∑ i, ind (W i (gets W A x i)) by simp [ind,B],
      ← sum_add_distrib]
    have one (i) : ind (¬W i (gets W A x i)) + ind (W i (gets W A x i)) = 1 := by
      unfold ind; split_ifs <;> simp_all only [zero_add,add_zero]
    simp [one]
  linarith only [tot,h]


def unitBid (l : ℝ) (x : Bid α L) : ℝ := min (1/24) (l * cost x)

def credit (l : ℝ) (x : Fin n → Bid α L) (i j : Fin n) : ℝ :=
  if j = i ∨ j ∈ still W x i then 0 else unitBid l (x j)

lemma per_row (x : Fin n → Bid α L) (i : Fin n) {l : ℝ} (hl : 0 < l)
    {K : ℝ} (cap : AtMost W K) :
    (∑ j, unitBid l (x j)) - l * cost (x i) - K / 24 ≤ ∑ j, credit W l x i j := by
  have bound : ((still W x i).card : ℝ) ≤ K := by
    refine cap _ (board x (univ.erase i)) (fun _ h => (mem_filter.mp h).2) ?_
    exact fun _ h _ h' => boards x _ (mem_filter.mp h).1 (mem_filter.mp h').1
  have row : (∑ j, unitBid l (x j)) ≤ (∑ j, credit W l x i j) + l * cost (x i) +
      ((still W x i).card : ℝ) * (1/24) := by
    rw [show l * cost (x i) = ∑ j, if j = i then l * cost (x j) else 0 by simp,
      show ((still W x i).card : ℝ) * (1/24) = ∑ j, if j ∈ still W x i then (1/24:ℝ) else 0
        by simp,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have u : 0 ≤ l * cost (x j) := mul_nonneg hl.le (cost_nonneg _)
    by_cases e : j = i
    · simp only [credit,e,true_or,if_true, zero_add]
      exact le_add_of_le_of_nonneg (min_le_right _ _) (by split <;> norm_num)
    by_cases h : j ∈ still W x i
    · simpa [credit,e,h,unitBid] using (min_le_left (1/24:ℝ) (l * cost (x j)))
    simp [credit,e,h]
  linarith only [bound,row]

lemma per_test (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n)
    {l : ℝ} (hl : 0 < l) :
    l * cost (against W A x i) + l * cost (x i) +
        (if i ∈ Aᶜ then ∑ j ∈ A, credit W l x i j else 0) ≤ ∑ j, l * cost (x j) := by
  let B := table W A x i
  have upper : cost (against W A x i) ≤ ∑ j ∈ B, cost (x j) := by
    unfold cost
    rw [sum_comm (s:=B)]
    refine sum_le_sum fun e _ => ?_
    have p : (B.sup fun j => x j e).val ≤ ∑ j ∈ B, (x j e).val := by
      by_cases h : B.Nonempty
      · obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup B h (fun j => x j e)
        rw [eq]
        exact single_le_sum (f:=fun j => (x j e).val) (fun _ _ => Nat.zero_le _) hj
      rw [not_nonempty_iff_eq_empty.mp h, sup_empty, sum_empty]
      exact le_rfl
    change ((B.sup fun j => x j e).val : ℝ) ≤ _
    exact_mod_cast p
  have u : l * cost (against W A x i) ≤ ∑ j, if j ∈ B then l * cost (x j) else 0 := by
    simpa [← sum_filter, ← mul_sum] using mul_le_mul_of_nonneg_left upper hl.le
  refine le_trans (add_le_add (add_le_add u le_rfl) le_rfl) ?_
  rw [show l * cost (x i) = ∑ j, if j = i then l * cost (x j) else 0 by simp,
    show (if i ∈ Aᶜ then ∑ j ∈ A, credit W l x i j else 0) =
      ∑ j, if i ∈ Aᶜ ∧ j ∈ A then credit W l x i j else 0 by
      by_cases hi : i ∈ Aᶜ <;> simp [hi],
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn := mul_nonneg hl.le (cost_nonneg (x j))
  by_cases e : j = i
  · subst j
    simp [B,table]
  by_cases h : i ∈ Aᶜ ∧ j ∈ A
  · have ni := mem_compl.mp h.1
    by_cases ha : j ∈ still W x i
    · simp [B,table,credit,e,ni,h.2,ha]
    · simpa [B,table,credit,e,ni,h.2,ha,unitBid] using (min_le_right (1/24:ℝ) (l * cost (x j)))
  simp only [if_neg h, if_neg e,add_zero]
  split <;> first | exact nn | exact le_rfl


def Q (l : ℝ) (A : Finset (Fin n)) (x : Fin n → Bid α L) :=
  ∑ i, charge (W i) l n (x i) (against W A x i)

lemma tally (A : Finset (Fin n)) (x : Fin n → Bid α L) {l : ℝ}
    (hl : 0 < l) (hn : 0 < n) {K : ℝ} (cap : AtMost W K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) :
    (n:ℝ) - K - K / 96 ≤ Q W l A x -
    (∑ i ∈ Aᶜ, ∑ j ∈ A, credit W l x i j) / n +
    (∑ i, ∑ j, credit W l x i j) / n / 4 := by
  have tests := sum_le_sum (s:=univ) (fun i _ => per_test W A x i hl)
  have rows := sum_le_sum (s:=univ) (fun i _ => per_row W x i hl cap)
  have nn : 0 ≤ ∑ i, l * cost (x i) := sum_nonneg fun i _ => mul_nonneg hl.le (cost_nonneg _)
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tests
  simp only [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at rows
  have ct := count W cap mono A x
  have eq : Q W l A x = (∑ i, ind (¬ W i (gets W A x i))) +
      ((∑ i, l * cost (x i)) - (∑ i, unitBid l (x i))/4) -
        (∑ i, l * cost (against W A x i))/n := by
    simp only [Q,charge,fee,unitBid,gets,sum_add_distrib,sum_sub_distrib,div_mul_eq_mul_div,
      ← sum_div]
  rw [eq]
  have hn' : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn'
  simp only [mul_add, mul_sub, mul_div_assoc', mul_div_cancel₀ _ hn'.ne']
  linarith only [tests, rows, nn, mul_le_mul_of_nonneg_left ct hn'.le]

lemma choose_color {X : Type} [Fintype X] (p : X → ℝ)
    (u : X → Fin n → Fin n → ℝ) (diag : ∀ x i, u x i i = 0) :
    ∃ A : Finset (Fin n), (∑ x, p x * ((∑ i, ∑ j, u x i j)/4)) ≤
      ∑ x, p x * ∑ i ∈ Aᶜ, ∑ j ∈ A, u x i j := by
  let v i j := ∑ x, p x * u x i j
  obtain ⟨A,h⟩ := color (fun A => ∑ i ∈ Aᶜ, ∑ j ∈ A, -v i j)
    (fun i j => -v i j) (fun _ => le_rfl) (fun i => by simp [v,diag])
  have eq (S T : Finset (Fin n)) : (∑ x, p x * ∑ i ∈ S, ∑ j ∈ T, u x i j) =
      ∑ i ∈ S, ∑ j ∈ T, v i j := by
    simp only [mul_sum,v]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  refine ⟨A,?_⟩
  simp only [← mul_div_assoc, ← sum_div, eq]
  simp only [sum_neg_distrib] at h
  linarith only [h]

lemma lower {K : ℝ} (cap : AtMost W K) (hn : 0 < n)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) {C : Fin n → Fin n → Finset α}
    (hc : mms_cut_blocks W C) {l : ℝ} (hl : 0 < l) :
    (n:ℝ) - K - K / 96 ≤ (n:ℝ) * (1/2 - 1/128 + l * Fintype.card α) := by
  have dn : 0 < l / (n:ℝ) := by positivity
  obtain ⟨L,large⟩ := exists_nat_gt (1 / (l / (n:ℝ)))
  have capL : 1 ≤ l / n * L := by rw [mul_comm]; exact ((div_lt_iff₀ dn).mp large).le
  choose p p0 p1 hp using fun i => strategy hl hn capL (mono i) (hc i).1 (hc i).2
  let w (x : Fin n → Bid α L) := ∏ i, p i (x i)
  obtain ⟨A,hA⟩ := choose_color w (credit W l) (fun x i => by simp [credit])
  let V := 1/2 - 1/128 + l * Fintype.card α
  have hi : (∑ x, w x * Q W l A x) ≤ n * V := by
    have test (i : Fin n) : (∑ x, w x * charge (W i) l n (x i) (against W A x i)) ≤ V := by
      apply resample p p0 p1 i (fun x => charge (W i) l n (x i) (against W A x i))
      intro x
      simp only [Function.update_self, stable]
      exact hp i _
    unfold Q
    simp only [mul_sum]
    rw [sum_comm]
    simpa using (sum_le_sum (s:=univ) (fun i _ => test i))
  have lo := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (tally W A x hl hn cap mono)
    (show 0 ≤ w x from prod_nonneg fun i _ => p0 _ _)
  have e : ∑ x, w x = 1 := mass p p1
  conv_lhs at lo => rw [← sum_mul,e,one_mul]
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_sub_distrib,sum_add_distrib,← sum_div] at lo
  simp only [← mul_div_assoc, ← sum_div] at hA
  change _ ≤ n * V
  have ha := div_le_div_of_nonneg_right hA (show (0:ℝ) ≤ n by positivity)
  rw [div_right_comm] at ha
  exact lo.trans (by linarith only [hi,ha])

end
end MmsReoffer

theorem mms_half_winners_improved (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, 388 * (Finset.univ.filter fun i =>
      (1/2:ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i)).card ≥ 195*n := open Finset MmsReoffer in by
  classical
  let W (i : Fin n) (S : Finset (Fin m)) := (1/2:ℝ)*maximin_share (v i) n ≤ v i S
  have mono : ∀ i S T, S ⊆ T → W i S → W i T :=
    fun i S T h w => le_trans w ((hv i).2.1.2 S T h)
  obtain ⟨C,hC⟩ := mms_share_blocks hn v (fun i => (hv i).2.2)
  let win (σ : Fin m → Fin n) := (univ.filter fun i => W i (bundle_of σ i)).card
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨σ,_,best⟩ := exists_max_image univ win univ_nonempty
  have cap : AtMost W (win σ) := by
    intro B S ok sep
    let τ (e : Fin m) := if h : ∃ i ∈ B, e ∈ S i then h.choose else (⟨0,hn⟩ : Fin n)
    suffices B.card ≤ win τ by exact_mod_cast this.trans (best τ (mem_univ _))
    refine card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,mono i _ _ ?_ (ok i hi)⟩)
    intro e he
    have ex : ∃ j ∈ B, e ∈ S j := ⟨i,hi,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [τ,dif_pos ex]
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (sep _ ex.choose_spec.1 _ hi ne) ex.choose_spec.2 he
  refine ⟨σ,?_⟩
  change 195*n ≤ 388*win σ
  suffices (195:ℝ)*n ≤ 388*win σ by exact_mod_cast this
  by_contra! bad
  let d : ℝ := 195*n - 388*win σ
  have pos : 0 < d := sub_pos.mpr bad
  let t := d / (1000*(n*m+1))
  have tp : 0 < t := by unfold t; positivity
  have eq : t * (1000*(n*m+1)) = d := div_mul_cancel₀ _ (by positivity)
  have lower' := MmsReoffer.lower W cap hn mono hC tp
  rw [Fintype.card_fin] at lower'
  unfold d at eq pos
  linarith only [lower',eq,pos,tp]
