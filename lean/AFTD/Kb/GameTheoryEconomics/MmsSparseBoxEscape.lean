import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseCountBound
import AFTD.Kb.GameTheoryEconomics.MmsBoxEscape
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# mms_sparse_box_escape

Topic: fair_division   Node: ebf49a869c9a

Provenance: helper lemma. OP-4106, IN-2760. See state/campaigns/subadditive_half_mms/sparse_retry.md and experiment 78969. Two levels of adaptive bids for ordinary n-way shares. Compare the incidence-three case subadditive_half_mms_three_interested and the pair overlap bounds in subadditive_half_mms_large_popular_goods.

For positive T with 1000 T ≤ n ≤ 2000 T and 40000 s ≤ T, let each of n players have two probability laws on a finite action type and an arbitrary loss predicate on profiles of tier and action. Given any 50 fixed low actions per player, allow at most 200 s exceptional players. For each player and tier except for the exceptional low tiers, and all additional menus of at most 100 T low and 2 T high entries in total, require a set of probability at most 2/3 under that law covering every possible losing action at this tier against opponents using the supplied menus or the fixed low lists. Then some profile has no losses.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
namespace MmsSparseRetry
open Finset MmsRetryBox MmsBids
open scoped Classical
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def mix {Y : Type} (A : I → Prop) (v z : I → Y) (s : I) := if A s then z s else v s

lemma freeze (p : I → X → ℝ) (p0 : ∀ i x, 0 ≤ p i x) (pn : ∀ i, ∑ x, p i x = 1)
    (E : (I → X) → Prop) (A : I → Prop) (k : ℕ)
    (h : ∀ v, ∃ R : Finset I, k ≤ R.card ∧ ∀ i ∈ R, thin p (fun x => E (mix A v x)) i) :
    prob p E ∅ ≤ (3/4:ℝ)^k := by
  let Z := I → X × X
  let w (z : Z) := ∏ i, twice (p i) (z i)
  have w0 (z : Z) : 0 ≤ w z := prod_nonneg fun i _ => mul_nonneg (p0 i _) (p0 i _)
  have w1 : ∑ z, w z = 1 := mass (fun i => twice (p i)) (fun i => twice_sum (pn i))
  let g (z : Z) := ind (E fun i => (z i).1)
  have red (F : (I → X) → Prop) (z : Z) : hit F ∅ z ↔ F (fun i => (z i).1) := by
    constructor
    · rintro ⟨x,hx,e⟩
      have eq : x = (fun i => (z i).1) := funext fun i => by simpa using e i
      exact eq ▸ hx
    · exact fun ht => ⟨_,ht,fun _ => .inl rfl⟩
  let swap (a : Z × Z) := (mix A a.1 a.2, mix A a.2 a.1)
  have inv : Function.Involutive swap := by
    rintro ⟨v,z⟩
    apply Prod.ext <;> funext i <;> by_cases ha : A i <;> simp [swap,mix,ha]
  have wt (v z : Z) : w (mix A v z) * w (mix A z v) = w v * w z := by
    unfold w
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases ha : A i <;> simp [mix,ha,mul_comm]
  have each (v : Z) : ∑ z, w z * g (mix A v z) ≤ (3/4:ℝ)^k := by
    obtain ⟨R,hR,hthin⟩ := h (fun i => (v i).1)
    refine le_trans ?_ ((charge p p0 pn _ R hthin).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hR))
    unfold prob
    refine le_of_eq (sum_congr rfl fun z _ => ?_)
    rw [red]
    have e : (fun i => (mix A v z i).1) = mix A (fun i => (v i).1) (fun i => (z i).1) := by
      funext i
      by_cases ha : A i <;> simp [mix,ha]
    simp only [g,e,w]
  calc
    _ = ∑ a : Z × Z, w a.1 * w a.2 * g a.1 := by
      rw [Fintype.sum_prod_type]
      simp only [← sum_mul,← mul_sum,w1,mul_one]
      unfold prob
      exact sum_congr rfl fun z _ => by rw [red]
    _ = ∑ a : Z × Z, w a.1 * w a.2 * g (mix A a.1 a.2) := by
      rw [← Equiv.sum_comp inv.toPerm]
      refine sum_congr rfl fun a _ => ?_
      change w (mix A a.1 a.2) * w (mix A a.2 a.1) * _ = _
      rw [wt]
      rfl
    _ = ∑ v, w v * ∑ z, w z * g (mix A v z) := by
      rw [Fintype.sum_prod_type]
      simp only [mul_sum,mul_assoc]
    _ ≤ ∑ v, w v * (3/4:ℝ)^k := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (each v) (w0 v)
    _ = _ := by rw [← sum_mul,w1,one_mul]

variable {n T : ℕ}
abbrev Pos (n T : ℕ) := (Fin n × Fin 50) ⊕ Cell n T
def who : Pos n T → Fin n := Sum.elim Prod.fst Prod.fst
def high : Pos n T → Bool := Sum.elim (fun _ => false) (fun _ => true)
def active (c : State n T) := univ.filter fun i => c i ≠ 0
def takeout (c : State n T) (H : Finset (Fin n)) : Finset (Pos n T) :=
  ((active c \ H) ×ˢ (univ : Finset (Fin 50))).disjSum ((used c).filter fun e => ¬ e.2 = 0)

lemma reserve {s : ℕ} (c : State n T) (hc : numUsed c = T)
    (H : Finset (Fin n)) (hh : H.card ≤ 200*s) :
    T + 49*(active c).card - 10000*s ≤ (takeout c H).card := by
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

def offer (x : Pos n T → X) (e : Cell n T) (k : Fin 50) : Bool × X :=
  if e.2 = 0 then (false,x (.inl (e.1,k))) else (true,x (.inr e))

def defeated (B : Fin n → (Fin n → Bool × X) → Prop) (i : Fin n)
    (v : Fin n → Fin 50 → Bool × X) : Prop :=
  ∀ k, ∃ y, B i y ∧ y i = v i k ∧ ∀ j, ∃ l, y j = v j l

omit [Fintype X] in
lemma lost (B : Fin n → (Fin n → Bool × X) → Prop) (no : ∀ y, ∃ i, B i y)
    (v : Fin n → Fin 50 → Bool × X) : ∃ i, defeated B i v := by
  by_contra! h
  choose k hk using fun i => not_forall.mp (h i)
  obtain ⟨i,hi⟩ := no (fun j => v j (k j))
  exact hk i ⟨_,hi,rfl,fun j => ⟨k j,rfl⟩⟩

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

def choices (J : Finset I) (z : I → X × X) : Finset X :=
  (J.image fun i => (z i).1) ∪ (J.image fun i => (z i).2)

omit [Fintype I] [DecidableEq I] [Fintype X] in
lemma size (J : Finset I) (z : I → X × X) : (choices J z).card ≤ 2*J.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

omit [Fintype I] [DecidableEq I] [Fintype X] in
lemma belongs {J : Finset I} {z : I → X × X} {i : I} {x : X}
    (hi : i ∈ J) (he : x = (z i).1 ∨ x = (z i).2) : x ∈ choices J z := by
  rcases he with h|h
  · exact mem_union_left _ (mem_image.mpr ⟨i,hi,h.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i,hi,h.symm⟩)

def lows (c : State n T) (z : Pos n T → X × X) (j : Fin n) : Finset X :=
  if j ∈ active c then choices univ (fun k => z (.inl (j,k))) else ∅

def highs (c : State n T) (z : Pos n T → X × X) (j : Fin n) : Finset X :=
  choices (Ioc 0 (c j)) (fun t => z (.inr (j,t)))

omit [Fintype X] in
lemma total {c : State n T} (hc : numUsed c = T) (z : Pos n T → X × X) :
    (∑ j, (lows c z j).card) ≤ 100*T ∧ (∑ j, (highs c z j).card) ≤ 2*T := by
  have ac : (active c).card ≤ T := calc
    _ = ∑ _j ∈ active c, 1 := by simp
    _ ≤ ∑ j ∈ active c, (c j : ℕ) := sum_le_sum fun j hj => by
      have h := (mem_filter.mp hj).2
      exact (show (0 : Fin (T+1)) < c j from lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h))
    _ ≤ numUsed c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := hc
  constructor
  · calc _ ≤ ∑ j, if j ∈ active c then 100 else 0 := by
            refine sum_le_sum fun j _ => ?_
            by_cases h : j ∈ active c
            · rw [lows, if_pos h,if_pos h]
              exact (size _ _).trans (by simp)
            · simp [lows,h]
         _ ≤ _ := by
            rw [← sum_filter]
            simpa [mul_comm] using Nat.mul_le_mul_left 100 ac
  · calc _ ≤ ∑ j, 2*(c j:ℕ) := by
            refine sum_le_sum fun j _ => (size _ _).trans ?_
            simp [Fin.card_Ioc]
         _ = _ := by rw [← mul_sum]; exact congrArg (2*·) hc

omit [Fintype X] in
lemma trace {c : State n T} {z : Pos n T → X × X} {v x : Pos n T → X}
    {s : Pos n T} (ex : ∀ j, j ≠ s → x j = (z j).1 ∨ x j = (z j).2)
    {y : Fin n → Bool × X}
    (hy : ∀ j, ∃ t ≤ c j, ∃ k, y j =
      offer (mix (fun u => who u ∈ active c) v x) (j,t) k)
    (j : Fin n) (ne : j ≠ who s) :
    if (y j).1 then (y j).2 ∈ highs c z j else
        ((y j).2 ∈ lows c z j ∨ ∃ k, (y j).2 = v (.inl (j,k))) := by
  obtain ⟨t,ht,k,ey⟩ := hy j
  rw [ey]
  by_cases h : t = 0
  · subst t
    by_cases a : j ∈ active c
    · simp only [offer, if_true, Bool.false_eq_true, if_false, mix,who,Sum.elim_inl,a,lows]
      left
      exact belongs (i:=k) (mem_univ _) (ex (.inl (j,k)) (fun e => ne (congrArg who e)))
    · simp only [offer, if_true,Bool.false_eq_true,if_false,mix,who,Sum.elim_inl,a]
      exact .inr ⟨k,rfl⟩
  · have pos : 0 < t := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h)
    have a : j ∈ active c := mem_filter.mpr ⟨mem_univ _,ne_of_gt (pos.trans_le ht)⟩
    simp only [offer,h,if_false,if_true,mix,who,Sum.elim_inr,a]
    exact belongs (i:=t) (mem_Ioc.mpr ⟨pos,ht⟩) (ex (.inr (j,t)) (fun e => ne (congrArg who e)))

lemma charged {c : State n T} {H : Finset (Fin n)} {s : Pos n T} (hs : s ∈ takeout c H) :
    who s ∈ active c ∧ (high s = true ∨ who s ∉ H) := by
  rcases s with ⟨i,k⟩|⟨i,t⟩
  · have a := mem_sdiff.mp (mem_product.mp (inl_mem_disjSum.mp hs)).1
    exact ⟨a.1, .inr a.2⟩
  · have a : t < c i := (mem_filter.mp (mem_filter.mp (inr_mem_disjSum.mp hs)).1).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) a)⟩, .inl rfl⟩
end
end MmsSparseRetry

open Finset MmsBids MmsRetryBox MmsSparseRetry in
theorem mms_sparse_box_escape {X : Type} [Fintype X] {n s T : ℕ}
    (ht : 0 < T) (_lo : 1000*T ≤ n) (hi : n ≤ 2000*T) (hs : 40000*s ≤ T)
    (p : Fin n → Bool → X → ℝ) (p0 : ∀ i a x, 0 ≤ p i a x) (pn : ∀ i a, ∑ x, p i a x = 1)
    (B : Fin n → (Fin n → Bool × X) → Prop)
    (bad : ∀ w : Fin n → Fin 50 → X, ∃ H : Finset (Fin n), H.card ≤ 200*s ∧
      ∀ i a, (a = true ∨ i ∉ H) → ∀ U V : Fin n → Finset X,
      (∑ j, (U j).card) ≤ 100*T → (∑ j, (V j).card) ≤ 2*T →
      ∃ D : X → Prop, (∑ x, p i a x * ind (D x) ≤ 2/3) ∧
        ∀ y, B i y → (y i).1 = a →
          (∀ j, j ≠ i → (if (y j).1 then (y j).2 ∈ V j else
            ((y j).2 ∈ U j ∨ ∃ k, (y j).2 = w j k))) → D (y i).2) :
    ∃ y, ∀ i, ¬ B i y := by
  classical
  by_contra! no
  let A := univ.filter fun c : State n T => numUsed c = T
  let P (u : Pos n T) := p (who u) (high u)
  let E (c : State n T) (x : Pos n T → X) := stuck (defeated B) c (offer x)
  let w (z : Pos n T → X × X) := ∏ u, twice (P u) (z u)
  have w0 (z) : 0 ≤ w z := prod_nonneg fun u _ => mul_nonneg (p0 _ _ _) (p0 _ _ _)
  have w1 : ∑ z, w z = 1 := mass (fun u => twice (P u)) (fun u => twice_sum (pn _ _))
  have cover (z : Pos n T → X × X) : 1 ≤ ∑ c ∈ A, ind (hit (E c) ∅ z) := by
    obtain ⟨c,hc,hx⟩ := retry (T:=T) (defeated B) (lost B no) (offer (fun u => (z u).1))
    have ca : c ∈ A := mem_filter.mpr ⟨mem_univ _,hc⟩
    have he : hit (E c) ∅ z := ⟨_,hx,fun j => .inl rfl⟩
    exact (ind_true he).symm.le.trans (single_le_sum (f:=fun c => ind (hit (E c) ∅ z))
      (fun _ _ => ind_nonneg _) ca)
  have impossible : 1 < (1:ℝ) := calc
    1 = ∑ z, w z := w1.symm
    _ ≤ ∑ z, w z * ∑ c ∈ A, ind (hit (E c) ∅ z) :=
      sum_le_sum fun z _ => le_mul_of_one_le_right (w0 z) (cover z)
    _ = ∑ c ∈ A, prob P (E c) ∅ := by
      simp only [mul_sum,prob,w]
      rw [sum_comm]
    _ ≤ ∑ c ∈ A, (3/4:ℝ)^(T + 49*(active c).card - 10000*s) := by
      refine sum_le_sum fun c hc => ?_
      have hct := (mem_filter.mp hc).2
      apply freeze P (fun u => p0 _ _) (fun u => pn _ _) _ (fun u => who u ∈ active c)
      intro v
      obtain ⟨H,hH,ok⟩ := bad fun j k => v (.inl (j,k))
      refine ⟨takeout c H,reserve c hct H hH,fun u hu z => ?_⟩
      obtain ⟨act,either⟩ := charged hu
      obtain ⟨ul,vl⟩ := total hct z
      obtain ⟨D,hd,sub⟩ := ok (who u) (high u) either (lows c z) (highs c z) ul vl
      refine ⟨D,hd,fun x hx ex => ?_⟩
      obtain ⟨y,hy,eq,all⟩ := witness (B:=B) (c:=c)
        (x:=mix (fun u => who u ∈ active c) v x) hx hu
      have key := sub y hy (by rw [eq]) (MmsSparseRetry.trace ex all)
      simpa only [eq,mix,if_pos act] using key
    _ < 1 := mms_sparse_count_bound ht hi hs
  exact lt_irrefl _ impossible
