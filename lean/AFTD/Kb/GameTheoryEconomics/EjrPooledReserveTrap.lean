import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPooledReserve
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_pooled_reserve_trap

Topic: social_choice   Node: f70531350f8e

Provenance: helper lemma. OP-22, arXiv:2007.01795 Q2. A fractional variant of the fixed-target reserve criterion, motivated by the pricing argument in arXiv:2302.01989 and experiments 81910, 81918. The profile compresses the initial representation of the voters into one candidate, since only the two targets 13 and 16 are needed.

There is an approval profile on 64 voters and 30 candidates with a 12-member committee admitting pooled reserves separately at sizes 13 and 16, but no single additional candidate preserves both certificates.
-/

namespace EJRPool
open Finset

private def early (b : Fin 2) : Finset (Fin 64) :=
  insert 0 (univ.filter fun i => 1+4*b.val ≤ i.val ∧ i.val < 5+4*b.val)

private def arm (b : Fin 2) (a : Fin 4) : Finset (Fin 64) :=
  univ.filter fun i =>
    (1+4*b.val ≤ i.val ∧ i.val < 5+4*b.val ∧ i.val ≠ 1+4*b.val+a.val) ∨
    (9+4*b.val ≤ i.val ∧ i.val < 13+4*b.val ∧ i.val ≠ 9+4*b.val+a.val) ∨
    (17+8*b.val+2*a.val ≤ i.val ∧ i.val < 19+8*b.val+2*a.val)

private def block (c : Fin 30) : Fin 2 := ⟨(c.val-12)/9, by omega⟩
private def pos (c : Fin 30) : Fin 4 := ⟨(((c.val-12)%9)-1)/2, by omega⟩
private def head (b : Fin 2) : Fin 30 := ⟨12+9*b.val,by omega⟩
private def twin (b : Fin 2) (a : Fin 4) (j : Fin 2) : Fin 30 :=
  ⟨13+9*b.val+2*a.val+j.val,by omega⟩

private def back (c : Fin 30) : Finset (Fin 64) :=
  if c.val = 0 then univ.filter fun i => 9 ≤ i.val ∧ i.val < 33
  else if c.val < 12 then ∅
  else if (c.val-12)%9 = 0 then early (block c)
  else arm (block c) (pos c)

private def prof (i : Fin 64) : Finset (Fin 30) := univ.filter fun c => i ∈ back c
private def old : Finset (Fin 30) := Iio 12
private lemma oldSize : old.card = 12 := by decide

private lemma mem (i : Fin 64) (c : Fin 30) : c ∈ prof i ↔ i ∈ back c := by simp [prof]
private lemma usage (i : Fin 64) : (prof i ∩ old).card =
    if 9 ≤ i.val ∧ i.val < 33 then 1 else 0 := by
  have eq : prof i ∩ old = if 9 ≤ i.val ∧ i.val < 33 then {0} else ∅ := by
    ext c
    rw [mem_inter,mem,old,mem_Iio]
    by_cases z : c.val = 0
    · have eq : c = 0 := Fin.ext z
      subst c
      split <;> simp_all [back]
    · have ne : c ≠ 0 := by intro eq; subst c; simp at z
      have e : c < 12 ↔ c.val < 12 := Iff.rfl
      rw [e]
      by_cases r : c.val < 12 <;> split <;> simp [ne,r,back,z]
  rw [eq]
  split <;> simp

set_option maxHeartbeats 1400000 in
private lemma earlyData (b : Fin 2) : (early b).card = 5 ∧ 0 ∈ early b ∧
    ∀ i ∈ early b, i.val < 9 := by fin_cases b <;> decide
set_option maxHeartbeats 2400000 in
private lemma armData (b : Fin 2) (a : Fin 4) : (arm b a).card = 8 ∧
    ((arm b a).filter fun i => i.val < 9).card = 3 ∧
    ∀ i ∈ arm b a, i.val < 33 ∧ i ≠ 0 ∧
      ∀ d : Fin 2, (i ∈ early d ↔ b = d ∧ i.val < 9) := by
  fin_cases b <;> fin_cases a <;> decide

end EJRPool

namespace EJRPool
open Finset

private lemma headBack (b : Fin 2) : back (head b) = early b := by fin_cases b <;> rfl
private lemma twinBack (b : Fin 2) (a : Fin 4) (j : Fin 2) : back (twin b a j) = arm b a := by
  fin_cases b <;> fin_cases a <;> fin_cases j <;> rfl
private lemma earlyDisjoint (b d : Fin 2) (h : b ≠ d) :
    Disjoint ((early b).erase 0) (early d) := by
  revert h
  fin_cases b <;> fin_cases d <;> decide
private lemma earlyCohesive (b : Fin 2) : is_ejr_cohesive_group prof 13 1 (early b) := by
  refine ⟨by rw [(earlyData b).1]; decide,card_pos.mpr ⟨head b,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  intro i hi
  rw [mem,headBack]
  exact hi
private lemma lateCohesive (b : Fin 2) : is_ejr_cohesive_group prof 16 1 ((early b).erase 0) := by
  refine ⟨?_,card_pos.mpr ⟨head b,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  · rw [card_erase_of_mem (earlyData b).2.1,(earlyData b).1]
  · intro i hi
    rw [mem,headBack]
    exact (mem_erase.mp hi).2
private lemma armCohesive (b : Fin 2) (a : Fin 4) : is_ejr_cohesive_group prof 16 2 (arm b a) := by
  refine ⟨by rw [(armData b a).1],?_⟩
  have cf : ({twin b a 0,twin b a 1} : Finset (Fin 30)).card = 2 := by
    fin_cases b <;> fin_cases a <;> decide
  refine cf.ge.trans (card_le_card ?_)
  intro c hc
  simp only [mem_insert,mem_singleton] at hc
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
  rcases hc with rfl|rfl <;> rw [mem,twinBack] <;> exact hi

private lemma shape {t l : ℕ} (ht : t = 13 ∨ t = 16) (hl : 1 ≤ l)
    (G : Finset (Fin 64)) (co : is_ejr_cohesive_group prof t l G)
    (low : ∀ i ∈ G, (prof i ∩ old).card < l) :
    (l = 1 ∧ ∃ b, G ⊆ early b ∧ (t = 13 → G = early b) ∧ 4 ≤ G.card) ∨
    (l = 2 ∧ t = 16 ∧ ∃ b a, G = arm b a) := by
  have need : l*64 ≤ G.card*t := co.1
  have pick : ∃ c : Fin 30, 12 ≤ c.val ∧ G ⊆ back c := by
    by_contra bad
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.card from Nat.pos_of_ne_zero (fun e => by
      rw [e,zero_mul] at need; omega))
    apply (low i hi).not_ge
    refine co.2.trans (card_le_card ?_)
    intro c hc
    have u := (mem_filter.mp hc).2
    refine mem_inter.mpr ⟨u i hi,mem_Iio.mpr ?_⟩
    change c.val < 12
    by_contra! big
    exact bad ⟨c,big,fun j hj => (mem j c).mp (u j hj)⟩
  obtain ⟨c,hc,sub⟩ := pick
  rw [back,if_neg (by omega),if_neg (by omega)] at sub
  split at sub
  · have le := (card_le_card sub).trans (earlyData _).1.le
    refine Or.inl ⟨by rcases ht with rfl|rfl <;> omega,block c,sub,?_,by rcases ht with rfl|rfl <;> omega⟩
    intro e
    apply eq_of_subset_of_card_le sub
    rw [(earlyData _).1]
    subst t
    omega
  · have le := (card_le_card sub).trans (armData _ _).1.le
    have two : 2 ≤ l := by
      by_contra! one
      have low4 : G ⊆ (arm (block c) (pos c)).filter (fun i => i.val < 9) := by
        intro i hi
        have u := low i hi
        have lt := ((armData _ _).2.2 i (sub hi)).1
        rw [usage] at u
        refine mem_filter.mpr ⟨sub hi,?_⟩
        split at u <;> omega
      have := (card_le_card low4).trans (armData _ _).2.1.le
      rcases ht with rfl|rfl <;> omega
    rcases ht with rfl|rfl
    · omega
    · exact Or.inr ⟨by omega,rfl,block c,pos c,eq_of_subset_of_card_le sub (by rw [(armData _ _).1]; omega)⟩

end EJRPool

namespace EJRPool
open Finset

-- In units of 1/24, store the payment and the credit toward a level-two claim.
private def fees (i : Fin 64) : ℕ :=
  if i.val < 9 then 6 else if i.val < 17 then 5 else 0

private def gain (i : Fin 64) : ℕ :=
  if i.val < 9 then 3 else if i.val < 17 then 5 else 0

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private lemma fees_total : ∑ i, fees i = 94 := by decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
private lemma gain_arm (b : Fin 2) (a : Fin 4) : ∑ i ∈ arm b a, gain i = 24 := by
  fin_cases b <;> fin_cases a <;> decide

private lemma single_total (q : Fin 64 → ℚ) (G : Finset (Fin 64))
    (low : ∀ i ∈ G, (prof i ∩ old).card < 1) :
    (∑ i ∈ G, q i / ((1 - (prof i ∩ old).card : ℕ) : ℚ)) = ∑ i ∈ G, q i := by
  refine sum_congr rfl fun i hi => ?_
  have h : (prof i ∩ old).card = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (low i hi))
  simp [h]

private lemma gain_eq (i : Fin 64) :
    ((fees i : ℚ) / 24) / ((2 - (prof i ∩ old).card : ℕ) : ℚ) = (gain i : ℚ) / 24 := by
  rw [usage]
  by_cases il : i.val < 9
  · have h : ¬(9 ≤ i.val ∧ i.val < 33) := by omega
    rw [if_neg h]
    norm_num [fees, gain, il]
  by_cases ih : i.val < 17
  · have h : 9 ≤ i.val ∧ i.val < 33 := by omega
    rw [if_pos h]
    norm_num [fees, gain, il, ih]
  simp [fees, gain, il, ih]

private theorem initial (t : ℕ) (ht : t = 13 ∨ t = 16) : ejr_pooled_reserve prof old t := by
  rcases ht with rfl | rfl
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split <;> norm_num
    · norm_num [oldSize, Finset.sum_ite_eq']
    · intro l hl G co low
      rcases shape (Or.inl rfl) hl G co low with ⟨rfl, b, _, e, _⟩ | ⟨_, bad, _⟩
      · have hz : (0 : Fin 64) ∈ G := by
          rw [e rfl]
          exact (earlyData b).2.1
        rw [single_total (fun i => if i = 0 then 1 else 0) G low]
        simp [hz]
      · omega
  · refine ⟨fun i => (fees i : ℚ) / 24, ?_, ?_, ?_⟩
    · intro i
      positivity
    · rw [oldSize, ← Finset.sum_div, ← Nat.cast_sum, fees_total]
      norm_num
    · intro l hl G co low
      rcases shape (Or.inr rfl) hl G co low with ⟨rfl, b, hG, _, size⟩ | ⟨rfl, _, b, a, rfl⟩
      · rw [single_total (fun i => (fees i : ℚ) / 24) G low]
        have sums : (∑ i ∈ G, (fees i : ℚ) / 24) = ∑ _i ∈ G, (1 / 4 : ℚ) := by
          refine sum_congr rfl fun i hi => ?_
          have lt := (earlyData b).2.2 i (hG hi)
          norm_num [fees, lt]
        rw [sums, sum_const, nsmul_eq_mul]
        have bound : (4 : ℚ) ≤ (G.card : ℚ) := by exact_mod_cast size
        linarith
      · simp_rw [gain_eq]
        rw [← Finset.sum_div, ← Nat.cast_sum, gain_arm]
        norm_num

end EJRPool

namespace EJRPool

open Finset

private def earlyWeight (b c : Fin 2) (i : Fin 64) : ℕ :=
  if b ≠ c ∧ i ∈ (early b).erase 0 then 3 else 0

private def armWeight (b c : Fin 2) (a : Fin 4) (i : Fin 64) : ℕ :=
  if i ∈ arm b a then (if b = c ∨ 9 ≤ i.val then 2 else 1) else 0

private def totalWeight (c : Fin 2) (i : Fin 64) : ℕ :=
  (∑ b, earlyWeight b c i) + ∑ b, ∑ a, armWeight b c a i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem weightBound (c : Fin 2) (i : Fin 64) :
    totalWeight c i ≤ 6 := by
  fin_cases c <;> fin_cases i <;> decide

private theorem impossible (c : Fin 2) (q : Fin 64 → ℚ) (nonneg : ∀ i, 0 ≤ q i)
    (cap : (∑ i, q i) ≤ 3)
    (earlyCost : ∀ b : Fin 2, b ≠ c → 1 ≤ ∑ i ∈ (early b).erase 0, q i)
    (armCost : ∀ (b : Fin 2) (a : Fin 4),
      1 ≤ ∑ i ∈ arm b a, (if b = c ∨ 9 ≤ i.val then q i else q i / 2)) : False := by
  let e (b : Fin 2) (i : Fin 64) := (earlyWeight b c i : ℚ) * q i
  let f (b : Fin 2) (a : Fin 4) (i : Fin 64) := (armWeight b c a i : ℚ) * q i
  have he (b : Fin 2) : (if b ≠ c then (3 : ℚ) else 0) ≤ ∑ i, e b i := by
    by_cases h : b ≠ c
    · rw [if_pos h]
      calc
        (3 : ℚ) ≤ 3 * ∑ i ∈ (early b).erase 0, q i := by linarith [earlyCost b h]
        _ = ∑ i ∈ (early b).erase 0, e b i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          unfold e earlyWeight
          rw [if_pos ⟨h,hi⟩]
          norm_num
        _ = ∑ i, e b i := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          unfold e earlyWeight
          rw [if_neg (fun x => hi x.2)]
          norm_num
    · simp [e, earlyWeight, h]
  have ha (b : Fin 2) (a : Fin 4) : (2 : ℚ) ≤ ∑ i, f b a i := by
    calc
      (2 : ℚ) ≤ 2 * ∑ i ∈ arm b a,
          (if b = c ∨ 9 ≤ i.val then q i else q i / 2) := by linarith [armCost b a]
      _ = ∑ i ∈ arm b a, f b a i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : b = c ∨ 9 ≤ i.val
        · simp [f, armWeight, hi, h]
        · simp [f, armWeight, hi, h] <;> ring
      _ = ∑ i, f b a i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp [f, armWeight, hi]
  have hEarly : (3 : ℚ) ≤ ∑ b, ∑ i, e b i := by
    calc
      (3 : ℚ) = ∑ b : Fin 2, if b ≠ c then (3 : ℚ) else 0 := by
        fin_cases c <;> norm_num [Fin.sum_univ_two]
      _ ≤ _ := Finset.sum_le_sum fun b _ => he b
  have hArms : (16 : ℚ) ≤ ∑ b, ∑ a, ∑ i, f b a i := by
    calc
      (16 : ℚ) = ∑ _b : Fin 2, ∑ _a : Fin 4, (2 : ℚ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ha b a
  have bound (i : Fin 64) : (∑ b, e b i) + (∑ b, ∑ a, f b a i) ≤ 6 * q i := by
    have h : (totalWeight c i : ℚ) ≤ 6 := by exact_mod_cast weightBound c i
    calc
      _ = (totalWeight c i : ℚ) * q i := by
        simp only [totalWeight, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul, e, f]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (nonneg i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hEarly
  have swap (b : Fin 2) : (∑ a, ∑ i, f b a i) = ∑ i, ∑ a, f b a i := Finset.sum_comm
  simp_rw [swap] at hArms
  rw [Finset.sum_comm] at hArms
  linarith only [hsum, hEarly, hArms, cap]

end EJRPool

namespace EJRPool

open Finset

set_option maxHeartbeats 1000000 in
private theorem blocked (c : Fin 30) (hc : c ∉ old)
    (h13 : ejr_pooled_reserve prof (insert c old) 13)
    (h16 : ejr_pooled_reserve prof (insert c old) 16) : False := by
  have sz : (insert c old).card = 13 := by rw [card_insert_of_notMem hc, oldSize]
  have now (i : Fin 64) : (prof i ∩ insert c old).card =
      (if 9 ≤ i.val ∧ i.val < 33 then 1 else 0) + (if i ∈ back c then 1 else 0) := by
    rw [← usage i]
    by_cases h : i ∈ back c
    · rw [if_pos h, inter_insert_of_mem ((mem i c).mpr h),
        card_insert_of_notMem (fun h' => hc (mem_inter.mp h').2)]
    · rw [if_neg h, inter_insert_of_notMem (fun h' => h ((mem i c).mp h')), Nat.add_zero]
  have splitC : back c = early (block c) ∨ back c = arm (block c) (pos c) := by
    have h12 : 12 ≤ c.val := Nat.le_of_not_lt fun h => hc (mem_Iio.mpr h)
    unfold back
    rw [if_neg (show c.val ≠ 0 by omega), if_neg (Nat.not_lt.mpr h12)]
    split <;> simp
  rcases splitC with headCase | armCase
  · -- With a head elected, the opposite early group and all eight arms still have demands.
    obtain ⟨q,hq,cap,demand⟩ := h16
    rw [sz] at cap
    norm_num at cap
    refine impossible (block c) q hq (by linarith only [cap]) ?_ ?_
    · intro b hne
      have none (i : Fin 64) (hi : i ∈ (early b).erase 0) :
          (prof i ∩ insert c old).card = 0 := by
        have small := (earlyData b).2.2 i (mem_of_mem_erase hi)
        have out := disjoint_left.mp (earlyDisjoint b (block c) hne) hi
        rw [now, headCase, if_neg (show ¬ (9 ≤ i.val ∧ i.val < 33) by omega), if_neg out]
      refine (demand 1 le_rfl _ (lateCohesive b)
        (fun i hi => by rw [none i hi]; exact Nat.zero_lt_one)).trans_eq ?_
      exact sum_congr rfl fun i hi => by rw [none i hi]; norm_num
    · intro b a
      have utility (i : Fin 64) (hi : i ∈ arm b a) :
          (prof i ∩ insert c old).card = if b = block c ∨ 9 ≤ i.val then 1 else 0 := by
        obtain ⟨small,_,desc⟩ := (armData b a).2.2 i hi
        simp only [now, headCase, desc (block c)]
        split_ifs <;> omega
      refine (demand 2 (by decide) _ (armCohesive b a)
        (fun i hi => by rw [utility i hi]; split <;> decide)).trans_eq ?_
      apply sum_congr rfl
      intro i hi
      rw [utility i hi]
      split <;> norm_num
  · -- An arm misses all five voters of the opposite early group.
    obtain ⟨q,hq,cap,demand⟩ := h13
    rw [sz] at cap
    norm_num at cap
    let b : Fin 2 := ⟨1-(block c).val,by omega⟩
    have ne : block c ≠ b := by
      intro e
      have h := congrArg Fin.val e
      change (block c).val = 1-(block c).val at h
      omega
    have none (i : Fin 64) (hi : i ∈ early b) :
        (prof i ∩ insert c old).card = 0 := by
      have small := (earlyData b).2.2 i hi
      have out : i ∉ arm (block c) (pos c) := by
        intro ha
        exact ne ((((armData (block c) (pos c)).2.2 i ha).2.2 b).mp hi).1
      rw [now, armCase, if_neg (show ¬ (9 ≤ i.val ∧ i.val < 33) by omega), if_neg out]
    have due : 1 ≤ ∑ i ∈ early b, q i := by
      refine (demand 1 le_rfl _ (earlyCohesive b)
        (fun i hi => by rw [none i hi]; exact Nat.zero_lt_one)).trans_eq ?_
      exact sum_congr rfl fun i hi => by rw [none i hi]; norm_num
    have tot := due.trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ (early b)) (fun i _ _ => hq i))
    linarith only [tot, cap]

end EJRPool

open Finset EJRPool in

theorem ejr_pooled_reserve_trap :
    ∃ A : Fin 64 → Finset (Fin 30), ∃ W : Finset (Fin 30), W.card = 12 ∧
      ejr_pooled_reserve A W 13 ∧ ejr_pooled_reserve A W 16 ∧
      ¬ ∃ c ∉ W, ejr_pooled_reserve A (insert c W) 13 ∧
                 ejr_pooled_reserve A (insert c W) 16 := by
  refine ⟨prof,old,oldSize,initial 13 (.inl rfl),initial 16 (.inr rfl),?_⟩
  rintro ⟨c,h,p,q⟩
  exact blocked c h p q
