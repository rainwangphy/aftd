import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# mms_box_escape

Topic: fair_division   Node: dce4ba513cc3

Provenance: helper lemma. OP-4106, IN-2760. For the cost bound see Lemma 2 of Constant-Factor MMS Allocations Exist for Subadditive Valuations (https://www.cs.toronto.edu/~nisarg/papers/subadditive-mms.pdf). Compare its §5 for retry lists with a protection bid. arXiv:2611.05073, Theorem 1.4, repeats class draws a fixed number of times. Here alternative draws at spent positions bound the probability of many adaptive replacements. See state/campaigns/subadditive_half_mms/retry.md.

Let n be positive. Each player has a probability distribution on a common finite type of actions. Given arbitrary predicates for losing at a profile, suppose that for each player i and any sets of actions U j of total size at most 28n, there is a set of actions of i of probability at most two thirds containing its action in every losing profile for i in which each other player j chooses from U j. There is a profile where nobody loses.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
namespace MmsRetryBox
open Finset MmsBids
open scoped Classical
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def twice (p : X → ℝ) (a : X × X) : ℝ := p a.1 * p a.2
lemma twice_sum {p : X → ℝ} (pn : ∑ x, p x = 1) : ∑ a, twice p a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [twice, ← mul_sum, pn, mul_one]

def hit (E : (I → X) → Prop) (S : Finset I) (z : I → X × X) : Prop :=
  ∃ x, E x ∧ ∀ j, x j = (z j).1 ∨ j ∈ S ∧ x j = (z j).2

lemma either {p : X → ℝ} (pn : ∑ x, p x = 1) (p0 : ∀ x, 0 ≤ p x)
    (B : X → Prop) (h : ∑ x, p x * ind (B x) ≤ 2/3) :
    ∑ a, twice p a * (ind (B a.1) - 3/4 * ind (B a.1 ∨ B a.2)) ≤ 0 := by
  let t := ∑ x, p x * ind (B x)
  have t0 : 0 ≤ t := sum_nonneg fun x _ => mul_nonneg (p0 x) (ind_nonneg _)
  have eq (x y : X) : ind (B x ∨ B y) =
      ind (B x) + ind (B y) - ind (B x) * ind (B y) := by
    by_cases a : B x <;> by_cases b : B y <;> simp [ind,a,b]
  rw [Fintype.sum_prod_type]
  calc _ = ∑ x, (p x * ind (B x) / 4 - 3/4 * (p x - p x * ind (B x)) * t) := by
        refine sum_congr rfl fun x _ => ?_
        conv_rhs => lhs; rw [← mul_one (p x * ind (B x) / 4), ← pn]
        unfold t
        rw [mul_sum,mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun y _ => ?_
        simp only [twice,eq]
        ring
    _ ≤ 0 := by
      rw [sum_sub_distrib, ← sum_div, ← sum_mul, ← mul_sum, sum_sub_distrib, pn]
      change t/4 - 3/4 * (1-t) * t ≤ 0
      nlinarith [mul_nonneg (sub_nonneg.mpr h) t0]

def thin (p : I → X → ℝ) (E : (I → X) → Prop) (i : I) : Prop :=
  ∀ z : I → X × X, ∃ D : X → Prop,
    (∑ a, p i a * ind (D a) ≤ 2/3) ∧
    ∀ x, E x → (∀ j, j ≠ i → x j = (z j).1 ∨ x j = (z j).2) → D (x i)

def prob (p : I → X → ℝ) (E : (I → X) → Prop) (S : Finset I) : ℝ :=
  ∑ z : I → X × X, (∏ i, twice (p i) (z i)) * ind (hit E S z)

lemma expand (p : I → X → ℝ) (p0 : ∀ i a, 0 ≤ p i a) (pn : ∀ i, ∑ a, p i a = 1)
    (E : (I → X) → Prop) (S : Finset I) (i : I) (hi : i ∉ S) (h : thin p E i) :
    prob p E S ≤ 3/4 * prob p E (insert i S) := by
  let g z := ind (hit E S z) - 3/4 * ind (hit E (insert i S) z)
  have hv (z : I → X × X) : ∑ a, twice (p i) a * g (Function.update z i a) ≤ 0 := by
    let B (a : X) := ∃ x, E x ∧ x i = a ∧
        ∀ j, j ≠ i → x j = (z j).1 ∨ j ∈ S ∧ x j = (z j).2
    obtain ⟨D,hd,hsub⟩ := h z
    have small : ∑ a, p i a * ind (B a) ≤ 2/3 := by
      refine le_trans (sum_le_sum (s:=univ) (f:=fun a => p i a * ind (B a))
        (g:=fun a => p i a * ind (D a)) fun a _ => mul_le_mul_of_nonneg_left (ind_le ?_) (p0 i a)) hd
      rintro ⟨x,hx,rfl,t⟩
      exact hsub x hx fun j ne => (t j ne).imp_right And.right
    have h1 (a : X × X) : hit E S (Function.update z i a) ↔ B a.1 := by
      constructor
      · rintro ⟨x,hx,t⟩
        refine ⟨x,hx,by simpa [hi] using t i,fun j ne => ?_⟩
        simpa only [Function.update_of_ne ne] using t j
      · rintro ⟨x,hx,e,t⟩
        refine ⟨x,hx,fun j => ?_⟩
        by_cases ne : j = i
        · subst j; exact .inl (by simpa using e)
        · simpa only [Function.update_of_ne ne] using t j ne
    have h2 (a : X × X) : B a.1 ∨ B a.2 → hit E (insert i S) (Function.update z i a) := by
      have build (x : I → X) (hx : E x) (e : x i = a.1 ∨ x i = a.2)
          (t : ∀ j, j ≠ i → x j = (z j).1 ∨ j ∈ S ∧ x j = (z j).2) :
          hit E (insert i S) (Function.update z i a) := by
        refine ⟨x,hx,fun j => ?_⟩
        by_cases ne : j = i
        · subst j; simpa using e
        · simpa only [Function.update_of_ne ne, mem_insert, ne, false_or] using t j ne
      rintro (⟨x,hx,e,t⟩|⟨x,hx,e,t⟩)
      · exact build x hx (.inl e) t
      · exact build x hx (.inr e) t
    refine le_trans ?_ (either (pn i) (p0 i) B small)
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (p0 i a.1) (p0 i a.2))
    simp only [g,h1]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ind_le (h2 a)) (by norm_num)) _
  have step := resample (fun j => twice (p j)) (fun j a => mul_nonneg (p0 j a.1) (p0 j a.2))
    (fun j => twice_sum (pn j)) i g 0 hv
  simp only [g, mul_sub, sum_sub_distrib, sub_nonpos] at step
  unfold prob
  rw [mul_sum]
  refine step.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
  ring

lemma charge (p : I → X → ℝ) (p0 : ∀ i a, 0 ≤ p i a) (pn : ∀ i, ∑ a, p i a = 1)
    (E : (I → X) → Prop) (T : Finset I) (h : ∀ i ∈ T, thin p E i) :
    prob p E ∅ ≤ (3/4:ℝ)^T.card := by
  have key (S : Finset I) (hs : S ⊆ T) :
      prob p E ∅ ≤ (3/4:ℝ)^S.card * prob p E S := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
      exact (ih ((subset_insert _ _).trans hs)).trans
        (mul_le_mul_of_nonneg_left (expand p p0 pn E S i hi (h i (hs (mem_insert_self _ _)))) (by positivity))
  refine (key T (Subset.rfl)).trans (mul_le_of_le_one_right (by positivity) ?_)
  unfold prob
  have one := mass (fun j => twice (p j)) (fun j => twice_sum (pn j))
  rw [← one]
  exact sum_le_sum fun z _ => mul_le_of_le_one_right
    (prod_nonneg fun j _ => mul_nonneg (p0 j _) (p0 j _)) (by unfold ind; split <;> norm_num)

variable {n T : ℕ}
abbrev Cell (n T : ℕ) := Fin n × Fin (T+1)
abbrev State (n T : ℕ) := Fin n → Fin (T+1)
def numUsed (c : State n T) := ∑ i, (c i : ℕ)
def used (c : State n T) : Finset (Cell n T) := univ.filter fun s => s.2 < c s.1

lemma usedCard (c : State n T) : (used c).card = numUsed c := by
  rw [show (used c).card = ∑ _s ∈ used c, 1 by simp]
  unfold used numUsed
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  change ∑ _ ∈ (univ.filter fun j => j < c i), 1 = (c i : ℕ)
  have h : (univ.filter fun j => j < c i) = Iio (c i) := by ext; simp
  rw [h]
  simp [Fin.card_Iio]

def stuck (B : Fin n → (Fin n → X) → Prop) (c : State n T) (x : Cell n T → X) : Prop :=
  ∀ s ∈ used c, ∃ y, B s.1 y ∧ y s.1 = x s ∧ ∀ j, ∃ t ≤ c j, y j = x (j,t)

omit [Fintype X] in
lemma retry (B : Fin n → (Fin n → X) → Prop) (h : ∀ y, ∃ i, B i y) (x : Cell n T → X) :
    ∃ c : State n T, numUsed c = T ∧ stuck B c x := by
  suffices ∀ k ≤ T, ∃ c : State n T, numUsed c = k ∧ stuck B c x from this T le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, by simp [numUsed], fun s hs => ?_⟩
    simp [used] at hs
  | succ k ih =>
    intro hk
    obtain ⟨c,hc,ok⟩ := ih (by omega)
    obtain ⟨i,hi⟩ := h (fun j => x (j,c j))
    have small : (c i : ℕ) ≤ k := hc ▸ single_le_sum
      (f:=fun j => (c j : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    let u : Fin (T+1) := ⟨(c i : ℕ) + 1,by omega⟩
    let b := Function.update c i u
    have bi : b i = u := Function.update_self _ _ _
    have bj (j) (ne : j ≠ i) : b j = c j := Function.update_of_ne ne _ _
    have larger (j) : c j ≤ b j := by
      by_cases e : j = i
      · subst j; rw [bi]; exact Nat.le_succ _
      · rw [bj j e]
    refine ⟨b,?_,fun s hs => ?_⟩
    · have eq : ∑ j ∈ univ.erase i, (b j : ℕ) = ∑ j ∈ univ.erase i, (c j : ℕ) :=
        sum_congr rfl fun j hj => by rw [bj j (ne_of_mem_erase hj)]
      unfold numUsed at hc ⊢
      rw [← add_sum_erase _ _ (mem_univ i)] at hc ⊢
      rw [eq,bi]
      simp only [u]
      omega
    · by_cases old : s ∈ used c
      · obtain ⟨y,hy,ys,t⟩ := ok s old
        refine ⟨y,hy,ys,fun j => ?_⟩
        obtain ⟨a,ha,ea⟩ := t j
        exact ⟨a,ha.trans (larger j),ea⟩
      · have e : s = (i,c i) := by
          obtain ⟨j,t⟩ := s
          simp only [used,mem_filter,mem_univ,true_and,not_lt] at old hs
          by_cases ji : j = i
          · subst j; rw [bi] at hs
            have tv := Fin.lt_def.mp hs
            simp only [u] at tv
            exact Prod.ext rfl (le_antisymm (Nat.le_of_lt_succ tv : t ≤ c i) old)
          · rw [bj j ji] at hs
            exact (not_lt.mpr old hs).elim
        subst s
        exact ⟨_,hi,rfl,fun j => ⟨c j,larger j,rfl⟩⟩

lemma counts (n : ℕ) (hn : 0 < n) :
    ∑ c ∈ (univ.filter fun c : State n (13*n) => numUsed c = 13*n),
        (3/4:ℝ) ^ numUsed c < 1 := by
  let q : ℝ := 13/14
  let a : ℝ := 21/26
  have hq : 0 < q := by norm_num [q]
  have ha : 0 < a := by norm_num [a]
  have geom (k : ℕ) : (∑ i : Fin k, q^(i:ℕ)) ≤ 14 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, ← sum_mul]
      unfold q at *
      linarith
  let f (c : State n (13*n)) := ∏ i, q ^ (c i : ℕ)
  calc _ ≤ ∑ c : State n (13*n), a^(13*n) * f c := by
        rw [sum_filter]
        refine sum_le_sum fun c _ => ?_
        by_cases e : numUsed c = 13*n
        · rw [if_pos e]
          conv_rhs => lhs; rhs; rw [← e]
          unfold f numUsed
          rw [prod_pow_eq_pow_sum, ← mul_pow]
          norm_num [a,q,numUsed]
        · rw [if_neg e]
          exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => pow_nonneg hq.le _)
    _ = a^(13*n) * (∑ i : Fin (13*n+1), q^(i:ℕ))^n := by
        rw [← mul_sum]
        unfold f
        rw [← Fintype.prod_sum (fun _ : Fin n => fun i : Fin (13*n+1) => q^(i:ℕ))]
        simp
    _ ≤ a^(13*n) * 14^n := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (geom _) _) (by positivity)
    _ < 1 := by
        rw [pow_mul, ← mul_pow]
        exact pow_lt_one₀ (by positivity) (by norm_num [a]) (by omega)
end
end MmsRetryBox

open Finset MmsBids MmsRetryBox in
theorem mms_box_escape {X : Type} [Fintype X] {n : ℕ} (hn : 0 < n)
    (p : Fin n → X → ℝ) (p0 : ∀ i a, 0 ≤ p i a) (pn : ∀ i, ∑ a, p i a = 1)
    (B : Fin n → (Fin n → X) → Prop)
    (bad : ∀ (i : Fin n) (U : Fin n → Finset X), (∑ j, (U j).card) ≤ 28 * n →
      ∃ D : X → Prop, (∑ a, p i a * MmsBids.ind (D a) ≤ 2/3) ∧
      ∀ y, B i y → (∀ j, j ≠ i → y j ∈ U j) → D (y i)) :
    ∃ y, ∀ i, ¬ B i y := by
  classical
  by_contra! no
  let T := 13*n
  let A := univ.filter fun c : State n T => numUsed c = T
  let P (s : Cell n T) := p s.1
  have test (c : State n T) (hc : c ∈ A) (s : Cell n T) (hs : s ∈ used c) :
      thin P (stuck B c) s := by
    intro z
    let U (j : Fin n) := ((Iic (c j)).image fun t => (z (j,t)).1) ∪
        ((Iic (c j)).image fun t => (z (j,t)).2)
    have ucard (j) : (U j).card ≤ (c j : ℕ) + 1 + ((c j : ℕ) + 1) := by
      unfold U
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
        exact card_image_le.trans (by simp [Fin.card_Iic])
    have tot : ∑ j, (U j).card ≤ 28*n := by
      refine (sum_le_sum fun j _ => ucard j).trans ?_
      have he := (mem_filter.mp hc).2
      unfold numUsed T at he
      simp only [sum_add_distrib, sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      omega
    obtain ⟨D,hd,sub⟩ := bad s.1 U tot
    refine ⟨D,hd,fun x hx ex => ?_⟩
    obtain ⟨y,hy,ey,t⟩ := hx s hs
    rw [← ey]
    apply sub y hy
    intro j ne
    obtain ⟨a,ha,ea⟩ := t j
    rw [ea]
    have neq : (j,a) ≠ s := fun e => ne (congrArg Prod.fst e)
    rcases ex (j,a) neq with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨a,mem_Iic.mpr ha,e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a,mem_Iic.mpr ha,e.symm⟩)
  let w (z : Cell n T → X × X) := ∏ s, twice (P s) (z s)
  have w0 (z) : 0 ≤ w z := prod_nonneg fun s _ => mul_nonneg (p0 _ _) (p0 _ _)
  have w1 : ∑ z, w z = 1 := mass (fun s => twice (P s)) (fun s => twice_sum (pn _))
  have cover (z : Cell n T → X × X) : 1 ≤ ∑ c ∈ A, ind (hit (stuck B c) ∅ z) := by
    obtain ⟨c,hc,hx⟩ := retry (T:=T) B no (fun s => (z s).1)
    have ca : c ∈ A := mem_filter.mpr ⟨mem_univ _,hc⟩
    have he : hit (stuck B c) ∅ z := ⟨_,hx,fun j => .inl rfl⟩
    exact (ind_true he).symm.le.trans (single_le_sum (f:=fun c => ind (hit (stuck B c) ∅ z))
      (fun _ _ => ind_nonneg _) ca)
  have impossible : 1 < (1:ℝ) := calc
    1 = ∑ z, w z := w1.symm
    _ ≤ ∑ z, w z * ∑ c ∈ A, ind (hit (stuck B c) ∅ z) :=
      sum_le_sum fun z _ => le_mul_of_one_le_right (w0 z) (cover z)
    _ = ∑ c ∈ A, prob P (stuck B c) ∅ := by
      simp only [mul_sum,prob,w]
      rw [sum_comm]
    _ ≤ ∑ c ∈ A, (3/4:ℝ)^numUsed c := by
      refine sum_le_sum fun c hc => ?_
      rw [← usedCard]
      exact charge P (fun s => p0 s.1) (fun s => pn s.1) _ _ (test c hc)
    _ < 1 := counts n hn
  exact lt_irrefl _ impossible
