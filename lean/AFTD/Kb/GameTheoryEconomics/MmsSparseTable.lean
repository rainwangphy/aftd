import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsSparseCountBound
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# mms_sparse_table

Topic: fair_division   Node: 7d164fdf5c6a

Provenance: helper lemma. OP-4106, IN-2811. Helper for mms_sparse_permutation, using the plan and constants from IN-2760 in state/campaigns/subadditive_half_mms/permutation.md, experiments 78997 and 79711. Adapted from the two tiers in mms_sparse_box_escape and mms_sparse_bid_packing.

Take n players with two laws on a finite action space and arbitrary loss predicates. Assume T ≥ 100, n ≤ 4000000000000 T, and 2621440000 s ≤ T. Against any 160 low offers per player, allow at most 4096000 s exceptions for low draws. For each other player and tier, including high draws of exceptional players, against any additional menus totaling at most 320 T low and 2 T high actions there is a set of mass at most 2/3 containing every losing action against these offers. In an independent table with two alternatives per position, exclude an arbitrary event of probability at most 2/15. Some remaining table admits a loss-free choice from the first alternatives. Each player chooses one of its 160 initial offers or a high offer at a positive position, with total position sum at most T.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
namespace MmsPermRetry
open Finset MmsBids MmsRetryBox
open scoped Classical
noncomputable section
lemma growth (k : ℕ) (hk : k ≤ 4000000000000) :
    (1 + 1/1000000000000000:ℝ)^k ≤ 1 + (k:ℝ)/500000000000000 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (k:ℝ) ≤ 4000000000000 := by exact_mod_cast (show k ≤ 4000000000000 by omega)
    rw [pow_succ,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ) ≤ 1 + 1/1000000000000000)).trans
      (by linarith only [h])

lemma count {n s T : ℕ} (ht : 100 ≤ T)
    (hi : n ≤ 4000000000000*T) (hs : 2621440000*s ≤ T) :
    ∑ c ∈ (univ.filter fun c : State n T => numUsed c = T),
      (3/4:ℝ)^(T + 159*(univ.filter fun i => c i ≠ 0).card - 655360000*s) ≤ 1/4 := by
  let f (i : Fin (T+1)) := (9/10:ℝ)^(i:ℕ) * (if i ≠ 0 then (3/4:ℝ)^159 else 1)
  have f0 (i) : 0 ≤ f i := by unfold f; split <;> positivity
  have single : ∑ i, f i ≤ 1 + 1/1000000000000000 := by
    have head : f 0 = 1 := by simp [f]
    have tail (i : Fin T) : f i.succ = (9/10:ℝ)^(i:ℕ) * (9/10) * (3/4)^159 := by
      simp [f,pow_succ]
    rw [Fin.sum_univ_succ, head]
    simp only [tail, ← sum_mul]
    exact (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (MmsSparseCounts.geometric T) (by norm_num : (0:ℝ) ≤ 9/10))
      (by positivity : (0:ℝ) ≤ (3/4)^159))).trans (by norm_num)
  calc
    _ ≤ ∑ c : State n T, (9/10:ℝ)^T * ∏ i, f (c i) := by
      rw [sum_filter]
      refine sum_le_sum fun c _ => ?_
      by_cases hc : numUsed c = T
      · rw [if_pos hc]
        have eq : (T + 159*(univ.filter fun i => c i ≠ 0).card - 655360000*s) =
            (T - 655360000*s) + 159*(univ.filter fun i => c i ≠ 0).card := by omega
        unfold numUsed at hc
        unfold f
        rw [eq, pow_add, pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum, hc,
          ← prod_filter, prod_const, ← mul_assoc]
        have disc := (MmsSparseCounts.discount (s:=65536*s) (by omega : 40000*(65536*s) ≤ T))
        rw [← Nat.mul_assoc, show 10000*65536 = 655360000 by decide] at disc
        exact mul_le_mul_of_nonneg_right disc (by positivity)
      · rw [if_neg hc]
        exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => f0 _)
    _ = (9/10:ℝ)^T * (∑ i, f i)^n := by
      rw [← mul_sum, ← Fintype.prod_sum (fun _ : Fin n => f)]
      simp
    _ ≤ (9/10:ℝ)^T * (1 + 1/1000000000000000:ℝ)^(4000000000000*T) := by
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (sum_nonneg fun i _ => f0 i) single _).trans
          (pow_le_pow_right₀ (by norm_num) hi)) (by positivity)
    _ ≤ (19/20:ℝ)^T := by
      rw [pow_mul, ← mul_pow]
      have small : (1 + 1/1000000000000000:ℝ)^4000000000000 ≤ 21/20 :=
        (growth 4000000000000 le_rfl).trans (by norm_num)
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 9/10)).trans (by norm_num)) _
    _ ≤ (19/20:ℝ)^100 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    _ ≤ _ := by norm_num

variable {X : Type} [Fintype X] {n T : ℕ}

omit [Fintype X] in
lemma retry (B : Fin n → (Fin n → X) → Prop) (x : Cell n T → X)
    (h : ∀ c : State n T, numUsed c ≤ T → ∃ i, B i (fun j => x (j,c j))) :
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
    obtain ⟨i,hi⟩ := h c (by omega)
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

abbrev Pos (n T : ℕ) := (Fin n × Fin 160) ⊕ Cell n T
def who : Pos n T → Fin n := Sum.elim Prod.fst Prod.fst
def high : Pos n T → Bool := Sum.elim (fun _ => false) (fun _ => true)
def active (c : State n T) := univ.filter fun i => c i ≠ 0
def takeout (c : State n T) (H : Finset (Fin n)) : Finset (Pos n T) :=
  ((active c \ H) ×ˢ (univ : Finset (Fin 160))).disjSum ((used c).filter fun e => ¬ e.2 = 0)

lemma reserve {s : ℕ} (c : State n T) (hc : numUsed c = T)
    (H : Finset (Fin n)) (hh : H.card ≤ 4096000*s) :
    T + 159*(active c).card - 655360000*s ≤ (takeout c H).card := by
  have small : ((used c).filter fun e => e.2 = 0).card ≤ (active c).card := by
    refine le_trans (b:=((active c).image fun i => (i,(0:Fin (T+1)))).card) (card_le_card ?_) card_image_le
    rintro ⟨i,t⟩ he
    obtain ⟨a,e⟩ := mem_filter.mp he
    change t = 0 at e
    subst t
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ne_of_gt (mem_filter.mp a).2⟩,rfl⟩
  have split := card_filter_add_card_filter_not (s:=used c) (fun e : Cell n T => e.2 = 0)
  rw [usedCard,hc] at split
  have a : (active c).card ≤ (active c \ H).card + H.card := card_le_card_sdiff_add_card
  rw [takeout,card_disjSum,card_product,card_univ,Fintype.card_fin]
  omega

def offer (x : Pos n T → X) (e : Cell n T) (k : Fin 160) : Bool × X :=
  if e.2 = 0 then (false,x (.inl (e.1,k))) else (true,x (.inr e))

def defeated (B : Fin n → (Fin n → Bool × X) → Prop) (i : Fin n)
    (v : Fin n → Fin 160 → Bool × X) : Prop :=
  ∀ k, ∃ y, B i y ∧ y i = v i k ∧ ∀ j, ∃ l, y j = v j l

omit [Fintype X] in
lemma witness {B : Fin n → (Fin n → Bool × X) → Prop} {c : State n T}
    {x : Pos n T → X} (hx : stuck (defeated B) c (offer x))
    {H : Finset (Fin n)} {s : Pos n T} (hs : s ∈ takeout c H) :
    ∃ y, B (who s) y ∧ y (who s) = (high s,x s) ∧
       ∀ j, ∃ t ≤ c j, ∃ k, y j = offer x (j,t) k := by
  have h : ∃ e ∈ used c, ∃ k, e.1 = who s ∧ offer x e k = (high s,x s) := by
    rcases s with ⟨i,k⟩|⟨i,t⟩
    · have a := (mem_product.mp (inl_mem_disjSum.mp hs)).1
      have pos : c i ≠ 0 := (mem_filter.mp (mem_sdiff.mp a).1).2
      refine ⟨(i,0),mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (Fin.zero_le _) (Ne.symm pos)⟩,k,rfl,?_⟩
      simp [offer,high]
    · have a := mem_filter.mp (inr_mem_disjSum.mp hs)
      refine ⟨(i,t),a.1,0,rfl,?_⟩
      simp [offer,high,show t ≠ 0 from a.2]
  obtain ⟨e,he,k,eq,ek⟩ := h
  obtain ⟨v,hv,ev,vt⟩ := hx e he
  obtain ⟨y,hy,ey,yt⟩ := hv k
  rw [← eq]
  refine ⟨y,hy,by rw [ey,ev,ek], fun j => ?_⟩
  obtain ⟨l,hl⟩ := yt j
  obtain ⟨t,ht,et⟩ := vt j
  exact ⟨t,ht,l,by rw [hl,et]⟩

def lows (c : State n T) (z : Pos n T → X × X) (j : Fin n) : Finset X :=
  if j ∈ active c then MmsSparseRetry.choices univ (fun k => z (.inl (j,k))) else ∅

def highs (c : State n T) (z : Pos n T → X × X) (j : Fin n) : Finset X :=
  MmsSparseRetry.choices (Ioc 0 (c j)) (fun t => z (.inr (j,t)))

omit [Fintype X] in
lemma total {c : State n T} (hc : numUsed c = T) (z : Pos n T → X × X) :
    (∑ j, (lows c z j).card) ≤ 320*T ∧ (∑ j, (highs c z j).card) ≤ 2*T := by
  have ac : (active c).card ≤ T := calc
    _ = ∑ _j ∈ active c, 1 := by simp
    _ ≤ ∑ j ∈ active c, (c j : ℕ) := sum_le_sum fun j hj => by
      have h := (mem_filter.mp hj).2
      exact (show (0 : Fin (T+1)) < c j from lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h))
    _ ≤ numUsed c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := hc
  constructor
  · calc _ ≤ ∑ j, if j ∈ active c then 320 else 0 := by
            refine sum_le_sum fun j _ => ?_
            by_cases h : j ∈ active c
            · rw [lows, if_pos h,if_pos h]
              exact (MmsSparseRetry.size _ _).trans (by simp)
            · simp [lows,h]
         _ ≤ _ := by
            rw [← sum_filter]
            simpa [mul_comm] using Nat.mul_le_mul_left 320 ac
  · calc _ ≤ ∑ j, 2*(c j:ℕ) := by
            refine sum_le_sum fun j _ => (MmsSparseRetry.size _ _).trans ?_
            simp [Fin.card_Ioc]
         _ = _ := by rw [← mul_sum]; exact congrArg (2*·) hc

omit [Fintype X] in
lemma trace {c : State n T} {z : Pos n T → X × X} {v x : Pos n T → X}
    {s : Pos n T} (ex : ∀ j, j ≠ s → x j = (z j).1 ∨ x j = (z j).2)
    {y : Fin n → Bool × X}
    (hy : ∀ j, ∃ t ≤ c j, ∃ k, y j =
      offer (MmsSparseRetry.mix (fun u => who u ∈ active c) v x) (j,t) k)
    (j : Fin n) (ne : j ≠ who s) :
    if (y j).1 then (y j).2 ∈ highs c z j else
        ((y j).2 ∈ lows c z j ∨ ∃ k, (y j).2 = v (.inl (j,k))) := by
  obtain ⟨t,ht,k,ey⟩ := hy j
  rw [ey]
  by_cases h : t = 0
  · subst t
    by_cases a : j ∈ active c
    · simp only [offer, if_true, Bool.false_eq_true, if_false, MmsSparseRetry.mix,who,Sum.elim_inl,a,lows]
      left
      exact MmsSparseRetry.belongs (i:=k) (mem_univ _) (ex (.inl (j,k)) (fun e => ne (congrArg who e)))
    · simp only [offer, if_true,Bool.false_eq_true,if_false,MmsSparseRetry.mix,who,Sum.elim_inl,a]
      exact .inr ⟨k,rfl⟩
  · have pos : 0 < t := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h)
    have a : j ∈ active c := mem_filter.mpr ⟨mem_univ _,ne_of_gt (pos.trans_le ht)⟩
    simp only [offer,h,if_false,if_true,MmsSparseRetry.mix,who,Sum.elim_inr,a]
    exact MmsSparseRetry.belongs (i:=t) (mem_Ioc.mpr ⟨pos,ht⟩) (ex (.inr (j,t)) (fun e => ne (congrArg who e)))

lemma charged {c : State n T} {H : Finset (Fin n)} {s : Pos n T} (hs : s ∈ takeout c H) :
    who s ∈ active c ∧ (high s = true ∨ who s ∉ H) := by
  rcases s with ⟨i,k⟩|⟨i,t⟩
  · have a := mem_sdiff.mp (mem_product.mp (inl_mem_disjSum.mp hs)).1
    exact ⟨a.1, .inr a.2⟩
  · have a : t < c i := (mem_filter.mp (mem_filter.mp (inr_mem_disjSum.mp hs)).1).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) a)⟩, .inl rfl⟩
end
end MmsPermRetry

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 2400 in
open Finset MmsBids MmsRetryBox MmsPermRetry in
theorem mms_sparse_table {X : Type} [Fintype X] {n s T : ℕ}
    (ht : 100 ≤ T) (hi : n ≤ 4000000000000*T) (hs : 2621440000*s ≤ T)
    (p : Fin n → Bool → X → ℝ) (p0 : ∀ i a x, 0 ≤ p i a x) (pn : ∀ i a, ∑ x, p i a x = 1)
    (B : Fin n → (Fin n → Bool × X) → Prop)
    (bad : ∀ w : Fin n → Fin 160 → X, ∃ H : Finset (Fin n), H.card ≤ 4096000*s ∧
      ∀ i a, (a = true ∨ i ∉ H) → ∀ U V : Fin n → Finset X,
      (∑ j, (U j).card) ≤ 320*T → (∑ j, (V j).card) ≤ 2*T →
      ∃ D : X → Prop, (∑ x, p i a x * ind (D x) ≤ 2/3) ∧
        ∀ y, B i y → (y i).1 = a →
          (∀ j, j ≠ i → (if (y j).1 then (y j).2 ∈ V j else
            ((y j).2 ∈ U j ∨ ∃ k, (y j).2 = w j k))) → D (y i).2)
    (F : (Pos n T → X × X) → Prop)
    (hF : (∑ z, (∏ u, twice (p (who u) (high u)) (z u)) * ind (F z)) ≤ 2/15) :
    ∃ (z : Pos n T → X × X) (c : State n T) (k : Fin n → Fin 160),
      ¬ F z ∧ numUsed c ≤ T ∧
      ∀ i, ¬ B i (fun j => offer (fun u => (z u).1) (j,c j) (k j)) := by
  classical
  by_contra! no
  let A := univ.filter fun c : State n T => numUsed c = T
  let P (u : Pos n T) := p (who u) (high u)
  let E (c : State n T) (x : Pos n T → X) := stuck (defeated B) c (offer x)
  let w (z : Pos n T → X × X) := ∏ u, twice (P u) (z u)
  have w0 (z) : 0 ≤ w z := prod_nonneg fun u _ => mul_nonneg (p0 _ _ _) (p0 _ _ _)
  have w1 : ∑ z, w z = 1 := mass (fun u => twice (P u)) (fun u => twice_sum (pn _ _))
  have cover (z : Pos n T → X × X) : 1 ≤ ind (F z) + ∑ c ∈ A, ind (hit (E c) ∅ z) := by
    by_cases h : F z
    · rw [ind_true h]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => ind_nonneg _)
    let x := offer (T:=T) (n:=n) (fun u => (z u).1)
    have losers (c : State n T) (hc : numUsed c ≤ T) :
        ∃ i, defeated B i (fun j => x (j,c j)) := by
      by_contra! a
      choose k hk using fun i => not_forall.mp (a i)
      obtain ⟨i,hi⟩ := no z c k h hc
      exact hk i ⟨_,hi,rfl,fun j => ⟨k j,rfl⟩⟩
    obtain ⟨c,hc,hx⟩ := MmsPermRetry.retry (defeated B) x losers
    have ca : c ∈ A := mem_filter.mpr ⟨mem_univ _,hc⟩
    have he : hit (E c) ∅ z := ⟨_,hx,fun j => .inl rfl⟩
    refine le_trans ?_ (le_add_of_nonneg_left (ind_nonneg _))
    exact (ind_true he).symm.le.trans (single_le_sum (f:=fun c => ind (hit (E c) ∅ z))
      (fun _ _ => ind_nonneg _) ca)
  have small : ∑ c ∈ A, prob P (E c) ∅ ≤ 1/4 := calc
    _ ≤ ∑ c ∈ A, (3/4:ℝ)^(T + 159*(active c).card - 655360000*s) := by
      refine sum_le_sum fun c hc => ?_
      have hct := (mem_filter.mp hc).2
      apply MmsSparseRetry.freeze P (fun u => p0 _ _) (fun u => pn _ _) _ (fun u => who u ∈ active c)
      intro v
      obtain ⟨H,hH,ok⟩ := bad fun j k => v (.inl (j,k))
      refine ⟨takeout c H,reserve c hct H hH,fun u hu z => ?_⟩
      obtain ⟨act,either⟩ := charged hu
      obtain ⟨ul,vl⟩ := total hct z
      obtain ⟨D,hd,sub⟩ := ok (who u) (high u) either (lows c z) (highs c z) ul vl
      refine ⟨D,hd,fun x hx ex => ?_⟩
      obtain ⟨y,hy,eq,all⟩ := witness (B:=B) (c:=c)
        (x:=MmsSparseRetry.mix (fun u => who u ∈ active c) v x) hx hu
      have key := sub y hy (by rw [eq]) (MmsPermRetry.trace ex all)
      simpa only [eq,MmsSparseRetry.mix,if_pos act] using key
    _ ≤ _ := MmsPermRetry.count ht hi hs
  have impossible : 1 < (1:ℝ) := calc
    1 = ∑ z, w z := w1.symm
    _ ≤ ∑ z, w z * (ind (F z) + ∑ c ∈ A, ind (hit (E c) ∅ z)) :=
      sum_le_sum fun z _ => le_mul_of_one_le_right (w0 z) (cover z)
    _ = (∑ z, w z * ind (F z)) + ∑ c ∈ A, prob P (E c) ∅ := by
      simp only [mul_add,sum_add_distrib,mul_sum,prob,w]
      rw [sum_comm (s:=univ) (t:=A)]
    _ ≤ 2/15 + 1/4 := add_le_add hF small
    _ < 1 := by norm_num
  exact lt_irrefl _ impossible
