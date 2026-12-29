import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_four_high_credit_preservation

Topic: social_choice   Node: 46f82ba47cfe

Provenance: original. Related work: OP-22, IN-3090. A stronger budget for the preserved paired seed in ejr_pair_preservation_window at s=4, designed for ejr_high_after_early_jr. Compare arXiv:2007.01795 Question 2 and arXiv:2302.01989 Propositions 7–8. Adapt the paired mark construction and use a new affine price interpolation after the failure of fixing three choices per group in 90412. Experiment 90463 tested keeping two choices flexible. The theorem covers the whole ratio interval and claims only levels one early and four late.

In an approval election on n positive voters and m candidates let 0<a and 3a≤b<4a. For voter sets D ⊆ S suppose B is a candidate set with n|B|≤a|D| and every voter in D approves at least two members of B. There are candidate sets B ⊆ U ⊆ V with n|U|≤n|B|+a|S∖D|, and n|V| plus the sum over S of the following reserves at most b|S|. At v approved choices in V the reserve is b−va if (v+1)a≤b and zero otherwise. Every 1-cohesive group in S at size a has a member approving a choice in U, and every 4-cohesive group in S at size b has a member approving at least four choices in V.
-/

namespace EJRFlex
open Finset
variable {n m a b : ℕ}
private def piF (a b : ℕ) : ℚ := ((b:ℚ) - a) / 3
private def rhoF (a b : ℕ) : ℚ := ((b:ℚ) - a) / 2
private def fresh (D G : Finset (Fin n)) : ℚ := (G \ D).card
private def twice (D G : Finset (Fin n)) : ℚ := (G ∩ D).card
private def price (a b : ℕ) (L : ℚ) (D G : Finset (Fin n)) : ℚ :=
  piF a b * fresh D G + (rhoF a b + L*a/2) * twice D G
private def value (a b : ℕ) (L : ℚ) (D : Finset (Fin n)) (i : Fin n) (v : ℕ) : ℚ :=
  if i ∈ D then ((min 4 v - 2 : ℕ) : ℚ) * rhoF a b - L*a*((4-v : ℕ) : ℚ)/2
  else if v = 0 then 0 else (a:ℚ) + ((min 4 v - 1 : ℕ) : ℚ) * piF a b
private def val (A : Fin n → Finset (Fin m)) (a b : ℕ) (L : ℚ) (D : Finset (Fin n))
    (V : Finset (Fin m)) (i : Fin n) := value a b L D i (A i ∩ V).card
private def score (A : Fin n → Finset (Fin m)) (a b : ℕ) (L : ℚ) (D S : Finset (Fin n))
    (V : Finset (Fin m)) := ∑ i ∈ S, val A a b L D V i
private def affords (A : Fin n → Finset (Fin m)) (a b : ℕ) (L E : ℚ)
    (D S : Finset (Fin n)) (B V : Finset (Fin m)) :=
  V.card*(n:ℚ) ≤ B.card*(n:ℚ) + score A a b L D S V + L*E
private def holds (A : Fin n → Finset (Fin m)) (k r : ℕ)
    (S : Finset (Fin n)) (V : Finset (Fin m)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A k r G → ∃ i ∈ G, r ≤ (A i ∩ V).card
private def ready (A : Fin n → Finset (Fin m)) (D : Finset (Fin n)) (V : Finset (Fin m)) :=
  ∀ i ∈ D, 2 ≤ (A i ∩ V).card
private def bounded (A : Fin n → Finset (Fin m)) (a b : ℕ) (L : ℚ) (D S : Finset (Fin n)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A b 4 G → 0 < twice D G → (n:ℚ) ≤ price a b L D G
end EJRFlex



namespace EJRFlex
open Finset
variable {n m a b : ℕ}

private lemma monotone (lo : 3*a ≤ b) (_hi : b ≤ 4*a) {L : ℚ} (lk : -1 ≤ L)
    (D : Finset (Fin n)) (i : Fin n) {v w : ℕ} (dv : i ∈ D → 2 ≤ v) (h : v ≤ w) :
    value a b L D i v ≤ value a b L D i w := by
  have ha : 0 ≤ (a : ℚ) := Nat.cast_nonneg _
  have hb : 3*(a : ℚ) ≤ b := by exact_mod_cast lo
  have inc (k : ℕ) : ((min 4 v - k : ℕ) : ℚ) ≤ ((min 4 w - k : ℕ) : ℚ) := by
    exact_mod_cast (show min 4 v - k ≤ min 4 w - k by omega)
  unfold value
  by_cases d : i ∈ D
  · have rem (u : ℕ) (hu : 2 ≤ u) :
        ((4-u : ℕ) : ℚ) = 2 - ((min 4 u - 2 : ℕ) : ℚ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show 4-u + (min 4 u - 2) = 2 by omega)
    rw [if_pos d, if_pos d, rem v (dv d), rem w ((dv d).trans h)]
    have nn : 0 ≤ rhoF a b + L*a/2 := by
      unfold rhoF
      linarith only [hb,ha,mul_le_mul_of_nonneg_right lk ha]
    have hh := mul_le_mul_of_nonneg_right (inc 2) nn
    ring_nf at hh ⊢
    linarith only [hh]
  · rw [if_neg d, if_neg d]
    have nn : 0 ≤ piF a b := by unfold piF; linarith
    by_cases hv : v = 0
    · rw [if_pos hv]
      split
      · exact le_rfl
      · exact add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) nn)
    · rw [if_neg hv, if_neg (show w ≠ 0 by omega)]
      linarith only [mul_le_mul_of_nonneg_right (inc 1) nn]

private lemma higher (lo : 3*a ≤ b) (hi : b ≤ 4*a) {L : ℚ} (lk : 0 ≤ L)
    (D : Finset (Fin n)) (i : Fin n) {v w : ℕ}
    (dv : i ∈ D → 2 ≤ v) (h : v < w) (low : v < 4) :
    value a b L D i v + (if i ∈ D then rhoF a b + L*a/2 else piF a b) ≤
      value a b L D i w := by
  apply le_trans _ (monotone lo hi (L := L) (by linarith) D i (v := v+1)
    (fun d => (dv d).trans (Nat.le_succ _)) h)
  have hb : (b : ℚ) ≤ 4*a := by exact_mod_cast hi
  by_cases d : i ∈ D
  · have := dv d
    interval_cases v <;> norm_num [value, d, rhoF] <;> linarith
  · interval_cases v <;> norm_num [value, d, piF] <;> linarith

private lemma budget (lo : 3*a ≤ b) (hi : b < 4*a) {L : ℚ} (lk : -1 ≤ L)
    (D : Finset (Fin n)) (i : Fin n) (v : ℕ) (dv : i ∈ D → 2 ≤ v) :
    value a b L D i v + (if i ∈ D then (a:ℚ) else 0) +
      ((if b < (v+1)*a then 0 else b-v*a : ℕ) : ℚ) ≤ b := by
  have ha : 0 ≤ (a : ℚ) := Nat.cast_nonneg _
  have hb : 3*(a : ℚ) ≤ b := by exact_mod_cast lo
  have hc : (b : ℚ) < 4*a := by exact_mod_cast hi
  have hl : -(a : ℚ) ≤ L*a := by simpa using mul_le_mul_of_nonneg_right lk ha
  by_cases large : 3 ≤ v
  · have cut : b < (v+1)*a := hi.trans_le (Nat.mul_le_mul_right a (by omega))
    rw [if_pos cut]
    by_cases full : 4 ≤ v
    · have zero : 4-v = 0 := by omega
      have pos : v ≠ 0 := by omega
      by_cases d : i ∈ D <;>
        norm_num [value, d, pos, min_eq_left full, zero, rhoF, piF] <;> linarith
    · have eq : v = 3 := by omega
      subst v
      by_cases d : i ∈ D <;> norm_num [value, d, rhoF, piF] <;> linarith
  · have cut : (v+1)*a ≤ b := (Nat.mul_le_mul_right a (by omega : v+1 ≤ 3)).trans lo
    have sub : v*a ≤ b := (Nat.mul_le_mul_right a (by omega : v ≤ 3)).trans lo
    rw [if_neg (not_lt.mpr cut), Nat.cast_sub sub]
    have small : v ≤ 2 := by omega
    by_cases d : i ∈ D
    · have := dv d
      interval_cases v <;> norm_num [value, d, rhoF] <;> linarith
    · interval_cases v <;> norm_num [value, d, piF] <;> linarith

end EJRFlex


namespace EJRFlex
open Finset
variable {n m a b : ℕ}

private lemma transfer (A : Fin n → Finset (Fin m)) {K L E : ℚ} (kn : 0 ≤ K) (kl : K ≤ L)
    {D S : Finset (Fin n)} {B V : Finset (Fin m)} (pay : affords A a b K E D S B V) :
    affords A a b L E D S B V ∨ affords A a b (-1) E D S B V := by
  have interp :
      (K+1) * score A a b L D S V + (L-K) * score A a b (-1) D S V =
        (L+1) * score A a b K D S V := by
    unfold score
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold val value
    by_cases hi : i ∈ D
    · simp only [if_pos hi]
      ring
    · simp only [if_neg hi]
      ring
  unfold affords at pay ⊢
  by_contra! h
  have left := mul_lt_mul_of_pos_left h.1 (show 0 < K + 1 by linarith only [kn])
  have right := mul_le_mul_of_nonneg_left h.2.le (sub_nonneg.mpr kl)
  have mid := mul_le_mul_of_nonneg_left pay (show 0 ≤ L + 1 by linarith only [kn,kl])
  linarith only [left, right, mid, interp]

private lemma totalBudget (A : Fin n → Finset (Fin m)) (lo : 3*a ≤ b) (hi : b < 4*a)
    {D S : Finset (Fin n)} (ds : D ⊆ S) {B V : Finset (Fin m)}
    (cost : B.card*n ≤ D.card*a) (full : ready A D V) {L : ℚ} (lk : -1 ≤ L)
    (pay : affords A a b L 0 D S B V) :
    V.card*n + (∑ i ∈ S, let v := (A i ∩ V).card; if b < (v+1)*a then 0 else b-v*a)
      ≤ S.card*b := by
  let rem (i : Fin n) : ℕ :=
    let v := (A i ∩ V).card
    if b < (v+1)*a then 0 else b-v*a
  have h : (∑ i ∈ S, (val A a b L D V i + (if i ∈ D then (a:ℚ) else 0) + (rem i : ℚ)))
      ≤ ∑ _i ∈ S, (b : ℚ) := by
    apply sum_le_sum
    intro i _
    exact budget lo hi lk D i (A i ∩ V).card (full i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr ds, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul,
    ← Nat.cast_sum] at h
  have cq : (B.card : ℚ) * n ≤ (D.card : ℚ) * a := by exact_mod_cast cost
  unfold affords score at pay
  rw [mul_zero, add_zero] at pay
  have q : (V.card : ℚ)*n + ((∑ i ∈ S, rem i : ℕ) : ℚ) ≤ (S.card : ℚ)*b := by
    linarith only [cq, pay, h]
  change V.card*n + (∑ i ∈ S, rem i) ≤ S.card*b
  exact_mod_cast q

end EJRFlex

namespace EJRFlex
open Finset
variable {n m a b : ℕ}

private lemma chooseRate (A : Fin n → Finset (Fin m)) (ha : 0 < a) (L : ℚ)
    (lo : 0 ≤ L) (D S : Finset (Fin n)) (bd : bounded A a b L D S) :
    ∃ K : ℚ, 0 ≤ K ∧ K ≤ L ∧ bounded A a b K D S ∧
      (K = 0 ∨ ∃ G ⊆ S, is_ejr_cohesive_group A b 4 G ∧
        0 < twice D G ∧ price a b K D G = n) := by
  classical
  let T := S.powerset.filter fun G => is_ejr_cohesive_group A b 4 G ∧ 0 < twice D G
  let rate (G : Finset (Fin n)) :=
    ((n : ℚ) - price a b 0 D G) * 2 / ((a : ℚ) * twice D G)
  have pos : 0 < (a : ℚ) := Nat.cast_pos.mpr ha
  have slope (K : ℚ) (G : Finset (Fin n)) :
      K * ((a : ℚ) * twice D G) = (price a b K D G - price a b 0 D G) * 2 := by
    unfold price
    ring
  have enough (G : Finset (Fin n)) (h : 0 < twice D G) (K : ℚ) :
      rate G ≤ K ↔ (n : ℚ) ≤ price a b K D G := by
    unfold rate
    rw [div_le_iff₀ (mul_pos pos h), slope]
    constructor <;> intro e <;> linarith only [e]
  let R := insert (0 : ℚ) (T.image rate)
  have zero : (0 : ℚ) ∈ R := mem_insert_self _ _
  obtain ⟨K, hk, top⟩ := R.exists_max_image id ⟨0, zero⟩
  have ok : bounded A a b K D S := by
    intro G sub hg ht
    have g : G ∈ T := mem_filter.mpr ⟨mem_powerset.mpr sub, hg, ht⟩
    exact (enough G ht K).mp (top _ (mem_insert_of_mem (mem_image_of_mem rate g)))
  rcases mem_insert.mp hk with e | h
  · exact ⟨K, top _ zero, e.symm ▸ lo, ok, Or.inl e⟩
  obtain ⟨G, g, eq⟩ := mem_image.mp h
  obtain ⟨s, hg, ht⟩ := mem_filter.mp g
  have sub := mem_powerset.mp s
  have le : rate G ≤ L := (enough G ht L).mpr (bd G sub hg ht)
  refine ⟨K, top _ zero, eq ▸ le, ok, Or.inr ⟨G, sub, hg, ht, ?_⟩⟩
  unfold rate at eq
  rw [div_eq_iff (mul_pos pos ht).ne', slope] at eq
  linarith only [eq]

private lemma initialBound (A : Fin n → Finset (Fin m)) (ha : 0 < a)
    (h : 3*a ≤ b) (D S : Finset (Fin n)) : bounded A a b (2*(n:ℚ)) D S := by
  intro G _ _ ht
  have one : (1 : ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  have ab : (a : ℚ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
  have many : 1 ≤ twice D G := by
    unfold twice at ht ⊢
    have pos : 0 < (G ∩ D).card := Nat.cast_pos.mp ht
    exact_mod_cast (show 1 ≤ (G ∩ D).card from pos)
  have hp : 0 ≤ piF a b := div_nonneg (sub_nonneg.mpr ab) (by norm_num)
  have hr : 0 ≤ rhoF a b := div_nonneg (sub_nonneg.mpr ab) (by norm_num)
  have hf : 0 ≤ fresh D G := by unfold fresh; positivity
  calc
    (n : ℚ) ≤ n * (a : ℚ) := le_mul_of_one_le_right (by positivity) one
    _ ≤ rhoF a b + 2 * (n : ℚ) * a / 2 := by linarith only [hr]
    _ ≤ (rhoF a b + 2 * (n : ℚ) * a / 2) * twice D G :=
      le_mul_of_one_le_right (by positivity) many
    _ ≤ price a b (2 * (n : ℚ)) D G := le_add_of_nonneg_left (mul_nonneg hp hf)

end EJRFlex

namespace EJRFlex
open Finset
variable {n m a b : ℕ}
private lemma larger {A : Fin n → Finset (Fin m)} {U V : Finset (Fin m)}
    (sub : U ⊆ V) (i : Fin n) : (A i ∩ U).card ≤ (A i ∩ V).card :=
  card_le_card (inter_subset_inter_left sub)
private lemma onward {A : Fin n → Finset (Fin m)} {D : Finset (Fin n)} {U V : Finset (Fin m)}
    (r : ready A D U) (sub : U ⊆ V) : ready A D V :=
  fun i hi => (r i hi).trans (larger sub i)
private lemma keep {A : Fin n → Finset (Fin m)} {S : Finset (Fin n)} {U V : Finset (Fin m)}
    {k r : ℕ} (h : holds A k r S U) (sub : U ⊆ V) : holds A k r S V := by
  intro G gs co
  obtain ⟨i,hi,d⟩ := h G gs co
  exact ⟨i,hi,d.trans (larger sub i)⟩

private lemma splitSum {D G : Finset (Fin n)} (f : Fin n → ℚ)
    (x z : ℚ) (hx : ∀ i ∈ G, i ∉ D → x ≤ f i)
    (hz : ∀ i ∈ G, i ∈ D → z ≤ f i) :
    x * fresh D G + z * twice D G ≤ ∑ i ∈ G, f i := by
  have a : (∑ _i ∈ G \ D, x) ≤ ∑ i ∈ G \ D, f i := by
    refine sum_le_sum fun i hi => ?_
    exact hx i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  have b : (∑ _i ∈ G ∩ D, z) ≤ ∑ i ∈ G ∩ D, f i := by
    refine sum_le_sum fun i hi => ?_
    exact hz i (mem_inter.mp hi).1 (mem_inter.mp hi).2
  rw [← sum_sdiff (show G ∩ D ⊆ G from inter_subset_left), sdiff_inter_self_left]
  rw [sum_const,nsmul_eq_mul] at a b
  unfold fresh twice
  rw [mul_comm x,mul_comm z]
  exact add_le_add a b

private lemma splitScore {A : Fin n → Finset (Fin m)} (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    {K : ℚ} (kn : -1 ≤ K) {D S H : Finset (Fin n)} {V W : Finset (Fin m)}
    (sub : V ⊆ W) (ok : ready A D V) (hs : H ⊆ S) {g : ℚ}
    (pay : g ≤ score A a b K D H W) :
    score A a b K D (S \ H) V + g ≤ score A a b K D S W := by
  unfold score
  rw [← sum_sdiff hs]
  exact add_le_add (sum_le_sum fun i _ => monotone lo hi kn D i (ok i) (larger sub i)) pay

private lemma mass {A : Fin n → Finset (Fin m)} (D : Finset (Fin n))
    {G : Finset (Fin n)} (co : is_ejr_cohesive_group A b 4 G) :
    4 * (n:ℚ) ≤ (b:ℚ) * (fresh D G + twice D G) := by
  have h : (G \ D).card + (G ∩ D).card = G.card := card_sdiff_add_card_inter G D
  unfold fresh twice
  rw [← Nat.cast_add,h,mul_comm (b:ℚ)]
  exact_mod_cast co.1

private lemma pushOne (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    {G : Finset (Fin n)} {r k : ℕ} (h : is_ejr_cohesive_group A k r G) (hr : 0 < r) :
    ∃ c : Fin m, (∀ i ∈ G, c ∈ A i) ∧
      ∀ i ∈ G, min r ((A i ∩ V).card + 1) ≤ (A i ∩ insert c V).card := by
  classical
  let C := univ.filter fun c => ∀ i ∈ G, c ∈ A i
  have big : r ≤ C.card := h.2
  by_cases hC : C ⊆ V
  · obtain ⟨c,hc⟩ := card_pos.mp (hr.trans_le big)
    refine ⟨c,(mem_filter.mp hc).2,fun i hi => (min_le_left _ _).trans (big.trans (card_le_card ?_))⟩
    exact fun d hd => mem_inter.mpr ⟨(mem_filter.mp hd).2 i hi,mem_insert_of_mem (hC hd)⟩
  obtain ⟨c,hc,hv⟩ := not_subset.mp hC
  refine ⟨c,(mem_filter.mp hc).2,fun i hi => (min_le_right _ _).trans ?_⟩
  rw [inter_insert_of_mem ((mem_filter.mp hc).2 i hi),card_insert_of_notMem (fun he => hv (mem_inter.mp he).2)]

private lemma addMany (A : Fin n → Finset (Fin m)) (V : Finset (Fin m))
    {G : Finset (Fin n)} (h : is_ejr_cohesive_group A b 4 G) (r : ℕ) :
    ∃ W : Finset (Fin m), V ⊆ W ∧ W.card ≤ V.card + r ∧
      ∀ i ∈ G, min 4 ((A i ∩ V).card + r) ≤ (A i ∩ W).card := by
  induction r with
  | zero => exact ⟨V,Subset.rfl,le_rfl,fun _ _ => min_le_right _ _⟩
  | succ r ih =>
    obtain ⟨W,sub,wc,inc⟩ := ih
    obtain ⟨c,_,up⟩ := pushOne A W h (by decide)
    refine ⟨_,sub.trans (subset_insert c W),by have := card_insert_le c W; omega,?_⟩
    intro i hi
    have := up i hi
    have := inc i hi
    omega

private lemma combine {A : Fin n → Finset (Fin m)} {V W : Finset (Fin m)}
    {S H : Finset (Fin n)} {r k : ℕ} (old : holds A k r (S \ H) V)
    (sub : V ⊆ W) (each : ∀ i ∈ H, r ≤ (A i ∩ W).card) : holds A k r S W := by
  intro G gs co
  by_cases h : ∃ i ∈ G, i ∈ H
  · obtain ⟨i,ig,ih⟩ := h
    exact ⟨i,ig,each i ih⟩
  exact keep old sub G (fun i hi => mem_sdiff.mpr ⟨gs hi,fun j => h ⟨i,hi,j⟩⟩) co
end EJRFlex


namespace EJRFlex
open Finset
variable {n m a b : ℕ}

private lemma earn {A : Fin n → Finset (Fin m)} (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    {K : ℚ} (kn : 0 ≤ K) {D S H : Finset (Fin n)} {V W : Finset (Fin m)}
    (sub : V ⊆ W) (ok : ready A D V) (hs : H ⊆ S)
    (rate : (n:ℚ) ≤ price a b K D H)
    (miss : ∀ i ∈ H, (A i ∩ V).card < 4)
    (up : ∀ i ∈ H, min 4 ((A i ∩ V).card + 1) ≤ (A i ∩ W).card) :
    score A a b K D S V + n ≤ score A a b K D S W := by
  let f (i) := val A a b K D W i - val A a b K D V i
  have benefit (i) (ih : i ∈ H) :
      (if i ∈ D then rhoF a b + K*a/2 else piF a b) ≤ f i := by
    have sm := miss i ih
    have st := up i ih
    apply le_sub_iff_add_le'.mpr
    exact higher lo hi kn D i (ok i) (by omega) sm
  have pos : (n:ℚ) ≤ ∑ i ∈ H, f i := by
    exact rate.trans (splitSum (D := D) f _ _
      (fun i h z => by simpa only [if_neg z] using benefit i h)
      (fun i h z => by simpa only [if_pos z] using benefit i h))
  have big : (n:ℚ) ≤ ∑ i ∈ S, f i := by
    apply pos.trans
    exact sum_le_sum_of_subset_of_nonneg hs fun i _ _ =>
      sub_nonneg.mpr (monotone lo hi (by linarith : -1 ≤ K) D i (ok i) (larger sub i))
  unfold f at big
  rw [sum_sub_distrib] at big
  exact le_sub_iff_add_le'.mp big

private lemma priced (A : Fin n → Finset (Fin m)) (hn : 0 < n) (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    {K E : ℚ} (kn : 0 ≤ K) {D S : Finset (Fin n)}
    (pay : ∀ G ⊆ S, is_ejr_cohesive_group A b 4 G → (n:ℚ) ≤ price a b K D G)
    {B V : Finset (Fin m)} (ok : ready A D V) (cost : affords A a b K E D S B V) :
    ∃ W : Finset (Fin m), V ⊆ W ∧ holds A b 4 S W ∧ affords A a b K E D S B W := by
  suffices ext : ∀ d : ℕ, ∀ T : Finset (Fin m), m ≤ T.card + d →
      ready A D T → affords A a b K E D S B T →
      ∃ W : Finset (Fin m), T ⊆ W ∧ holds A b 4 S W ∧ affords A a b K E D S B W by
    exact ext m V (by omega) ok cost
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro T bound dbl bank
    by_cases stop : holds A b 4 S T
    · exact ⟨T,Subset.rfl,stop,bank⟩
    unfold holds at stop
    push Not at stop
    obtain ⟨G,gs,co,miss⟩ := stop
    obtain ⟨c,_,up⟩ := pushOne A T co (by decide)
    have sub := subset_insert c T
    have step := earn lo hi kn sub dbl gs (pay G gs co) miss up
    have more : T.card < (insert c T).card := by
      have sz : 0 < G.card := by
        by_contra! e
        have z : G.card = 0 := by omega
        have x := co.1
        rw [z,zero_mul] at x
        omega
      obtain ⟨v,hv⟩ := card_pos.mp sz
      apply card_lt_card
      refine ⟨sub,?_⟩
      intro rev
      have := larger (A := A) rev v
      have := up v hv
      have := miss v hv
      omega
    have lim := card_le_univ (insert c T)
    rw [Fintype.card_fin] at lim
    have next : affords A a b K E D S B (insert c T) := by
      have x : ((insert c T).card:ℚ) ≤ (T.card:ℚ)+1 := by exact_mod_cast card_insert_le c T
      unfold affords at bank ⊢
      linarith only [bank,step,mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α := ℚ) n)]
    obtain ⟨W,s,h,v⟩ := ih (d-1) (by omega) (insert c T) (by omega) (onward dbl sub) next
    exact ⟨W,sub.trans s,h,v⟩
end EJRFlex


namespace EJRFlex
open Finset
variable {n m a b : ℕ}

private lemma earlyMore {D S H : Finset (Fin n)} (hs : H ⊆ S)
    (x : (n:ℚ) ≤ (a:ℚ) * fresh D H)
    {B U : Finset (Fin m)} (bound : U.card*n ≤ B.card*n + ((S \ H) \ D).card*a) (c : Fin m) :
    (insert c U).card*n ≤ B.card*n + (S \ D).card*a := by
  have inc : n ≤ (H \ D).card*a := by
    unfold fresh at x
    rw [mul_comm] at x
    exact_mod_cast x
  have s : ((S \ H) \ D).card + (H \ D).card = (S \ D).card := by
    have e : (S \ H) \ D = (S \ D) \ (H \ D) := by
      ext i
      simp only [mem_sdiff]
      tauto
    rw [e]
    exact card_sdiff_add_card_eq_card (sdiff_subset_sdiff hs (Subset.refl D))
  have z := Nat.mul_le_mul_right n (card_insert_le c U)
  rw [Nat.add_mul,one_mul] at z
  rw [← s,Nat.add_mul]
  omega

private lemma smaller {H S : Finset (Fin n)} {A : Fin n → Finset (Fin m)}
    (hn : 0 < n) (hs : H ⊆ S) {r k : ℕ} (hr : 0 < r) (co : is_ejr_cohesive_group A k r H) :
    (S \ H).card < S.card := by
  have z : 0 < H.card := by
    by_contra! no
    have b := co.1
    rw [show H.card = 0 by omega,zero_mul] at b
    exact (Nat.mul_pos hr hn).not_ge b
  have := card_sdiff_add_card_eq_card hs
  omega

private lemma affordableAdd {A : Fin n → Finset (Fin m)} (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    {K E e : ℚ} (kn : -1 ≤ K) {D S H : Finset (Fin n)} {B V W : Finset (Fin m)}
    (ok : ready A D V) (hs : H ⊆ S) (sub : V ⊆ W) {r : ℕ} (sz : W.card ≤ V.card+r)
    (bank : affords A a b K (E+e) D (S \ H) B V)
    (extra : (r:ℚ)*n + K*e ≤ score A a b K D H W) : affords A a b K E D S B W := by
  have step := splitScore lo hi kn sub ok hs extra
  have cw : (W.card:ℚ) ≤ (V.card:ℚ)+r := by exact_mod_cast sz
  have cmp := mul_le_mul_of_nonneg_right cw (Nat.cast_nonneg (α := ℚ) n)
  unfold affords at bank ⊢
  linarith only [bank,step,cmp]

private lemma coverJR (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (lo : 3*a ≤ b) (hi : b ≤ 4*a) (D S : Finset (Fin n)) (B : Finset (Fin m))
    (ok : ready A D B) (E : ℚ) :
    ∃ U : Finset (Fin m), B ⊆ U ∧ U.card*n ≤ B.card*n + (S \ D).card*a ∧
      holds A a 1 S U ∧ affords A a b 0 E D S B U := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases endNow : holds A a 1 S B
    · refine ⟨B,Subset.rfl,Nat.le_add_right _ _,endNow,?_⟩
      have nonneg : 0 ≤ score A a b 0 D S B := by
        have pr : 0 ≤ piF a b := by
          unfold piF
          exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show a ≤ b by omega))) (by decide)
        have rr : 0 ≤ rhoF a b := by
          unfold rhoF
          exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show a ≤ b by omega))) (by decide)
        exact sum_nonneg fun i _ => by
          unfold val value
          simp only [zero_mul,zero_div,sub_zero]
          split_ifs <;> positivity
      unfold affords
      linarith
    unfold holds at endNow
    push Not at endNow
    obtain ⟨H,hs,co,bad⟩ := endNow
    have dis (i) (hi : i ∈ H) : i ∉ D := fun mem => by have := ok i mem; have := bad i hi; omega
    have eq : H \ D = H := by
      ext i
      exact mem_sdiff.trans ⟨And.left,fun h => ⟨h,dis i h⟩⟩
    have x : (n:ℚ) ≤ (a:ℚ) * fresh D H := by
      unfold fresh
      rw [eq,mul_comm]
      exact_mod_cast (show n ≤ H.card*a by simpa using co.1)
    obtain ⟨U,s,bound,jr,bank⟩ := ih (S \ H) (show S \ H ⊂ S from
      ⟨sdiff_subset,fun h => (smaller hn hs (by decide) co).not_ge (card_le_card h)⟩)
    obtain ⟨c,app,_⟩ := pushOne A U co (by decide)
    have u (i) (h : i ∈ H) : 1 ≤ (A i ∩ insert c U).card :=
      card_pos.mpr ⟨c,mem_inter.mpr ⟨app i h,mem_insert_self _ _⟩⟩
    refine ⟨_,s.trans (subset_insert c U),earlyMore hs x bound c,
      combine jr (subset_insert _ _) u,?_⟩
    apply affordableAdd lo hi (by decide : (-1:ℚ) ≤ 0) (onward ok s) hs
      (subset_insert c U) (card_insert_le c U) (E := E) (e := 0) (by simpa using bank)
    have gain : (a:ℚ) * fresh D H + 0 * twice D H ≤ score A a b 0 D H (insert c U) := by
      refine splitSum _ _ _ ?_ (fun i h mem => (dis i h mem).elim)
      intro i h nd
      have step := monotone lo hi (by decide : (-1:ℚ) ≤ 0) D i (fun m => (nd m).elim) (u i h)
      apply le_trans _ step
      simp [value,nd]
    simpa using (show (n:ℚ) ≤ score A a b 0 D H (insert c U) by linarith only [x,gain])
end EJRFlex


namespace EJRFlex
open Finset
variable {n m a b : ℕ}

private lemma earlyArithmetic (a b n x z : ℚ) (ap : 0 < a) (nn : 0 ≤ n)
    (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    (mass : 4*n ≤ b*(x+z)) (poor : (b-a)/3*x + (b-a)/2*z < n) : n ≤ a*x := by
  by_contra! h
  have ba : 0 < b-a := by linarith
  have bp : 0 < b := by linarith
  have u := mul_lt_mul_of_pos_left poor (mul_pos ap bp)
  have v := mul_le_mul_of_nonneg_left mass (mul_pos ap ba).le
  have w := mul_lt_mul_of_pos_left h (mul_pos bp ba)
  have q := mul_nonneg nn (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))
  linarith only [u,v,w,q]

private lemma freshEnough {A : Fin n → Finset (Fin m)} (ha : 0 < a)
    (lo : 3*a ≤ b) (hi : b ≤ 4*a) {D H : Finset (Fin n)}
    (co : is_ejr_cohesive_group A b 4 H)
    (poor : price a b 0 D H < (n:ℚ)) : (n:ℚ) ≤ (a:ℚ) * fresh D H := by
  apply earlyArithmetic (a:ℚ) b n (fresh D H) (twice D H) (by exact_mod_cast ha)
    (by positivity) (by exact_mod_cast lo) (by exact_mod_cast hi) (mass D co)
  simpa [price,piF,rhoF] using poor

private lemma refresh {A : Fin n → Finset (Fin m)} {S D H : Finset (Fin n)}
    {B U V : Finset (Fin m)}
    (co : is_ejr_cohesive_group A b 4 H) (hs : H ⊆ S)
    (x : (n:ℚ) ≤ (a:ℚ) * fresh D H) (r : ℕ)
    (bu : B ⊆ U) (uv : U ⊆ V) (bound : U.card*n ≤ B.card*n + ((S \ H) \ D).card*a)
    (jr : holds A a 1 (S \ H) U) :
    ∃ U' V' : Finset (Fin m), B ⊆ U' ∧ U' ⊆ V' ∧ V ⊆ V' ∧
      U'.card*n ≤ B.card*n + (S \ D).card*a ∧ holds A a 1 S U' ∧
      V'.card ≤ V.card+(r+1) ∧
      ∀ i ∈ H, min 4 ((A i ∩ V).card + (r+1)) ≤ (A i ∩ V').card := by
  obtain ⟨c,app,st⟩ := pushOne A V co (by decide)
  obtain ⟨W,s,wc,up⟩ := addMany A (insert c V) co r
  refine ⟨insert c U,W,bu.trans (subset_insert _ _),(insert_subset_insert c uv).trans s,
    (subset_insert _ _).trans s,earlyMore hs x bound c,combine jr (subset_insert _ _) ?_,
    by have := card_insert_le c V; omega,?_⟩
  · exact fun i h => card_pos.mpr ⟨c,mem_inter.mpr ⟨app i h,mem_insert_self _ _⟩⟩
  · intro i ih
    have := st i ih
    have := up i ih
    omega

private lemma markPay {A : Fin n → Finset (Fin m)} (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    {K : ℚ} (kn : 0 ≤ K) {D H : Finset (Fin n)} {V W : Finset (Fin m)}
    (co : is_ejr_cohesive_group A b 4 H) (ok : ready A D V)
    (eq : price a b K D H = n)
    (up : ∀ i ∈ H, min 4 ((A i ∩ V).card + 2) ≤ (A i ∩ W).card) :
    (2:ℚ)*n + K*((a:ℚ)*twice D H) ≤ score A a b K D H W := by
  have h := mass D co
  have hz : 0 ≤ twice D H := by unfold twice; positivity
  have diff : 0 ≤ (b:ℚ) - 2*a := sub_nonneg.mpr (by exact_mod_cast (show 2*a ≤ b by omega))
  refine le_trans ?_ (splitSum (D := D) (G := H) (val A a b K D W) ((a:ℚ) + piF a b)
    ((b:ℚ) - a) ?_ ?_)
  · unfold price piF rhoF at eq
    unfold piF
    linarith only [h,eq,mul_nonneg diff hz]
  · intro i ih nd
    have m : 2 ≤ (A i ∩ W).card := by have := up i ih; omega
    apply le_trans _ (monotone lo hi (by linarith : -1 ≤ K) D i (fun h => (nd h).elim) m)
    simp [value,nd]
  · intro i ih d
    have m : 4 ≤ (A i ∩ W).card := by have := up i ih; have := ok i d; omega
    apply le_trans _ (monotone lo hi (by linarith : -1 ≤ K) D i (fun _ => by decide) m)
    norm_num [value,d,rhoF]
    linarith

private lemma fullPay {A : Fin n → Finset (Fin m)} {K : ℚ}
    {D H : Finset (Fin n)} {W : Finset (Fin m)}
    (co : is_ejr_cohesive_group A b 4 H) (free : K = -1 ∨ twice D H = 0)
    (done : ∀ i ∈ H, 4 ≤ (A i ∩ W).card) :
    (4:ℚ)*n + K*((a:ℚ)*twice D H) ≤ score A a b K D H W := by
  have h := mass D co
  refine le_trans ?_ (splitSum (D := D) (G := H) (val A a b K D W) b ((b:ℚ) - a) ?_ ?_)
  · rcases free with rfl|f
    · linarith only [h]
    · rw [f] at h ⊢
      linarith only [h]
  · intro i ih nd
    have m := done i ih
    unfold val
    norm_num [value,nd,show (A i ∩ W).card ≠ 0 by omega,min_eq_left m,piF]
    linarith
  · intro i ih d
    have m := done i ih
    unfold val
    norm_num [value,d,min_eq_left m, Nat.sub_eq_zero_of_le m,rhoF]
    linarith
end EJRFlex


namespace EJRFlex
open Finset
variable {n m a b : ℕ}

private def result (A : Fin n → Finset (Fin m)) (a b : ℕ) (L E : ℚ)
    (D S : Finset (Fin n)) (B : Finset (Fin m)) :=
  ∃ U V : Finset (Fin m), B ⊆ U ∧ U ⊆ V ∧
    U.card*n ≤ B.card*n + (S \ D).card*a ∧ holds A a 1 S U ∧ holds A b 4 S V ∧
    (affords A a b L E D S B V ∨ affords A a b (-1) E D S B V)

private lemma finishFull {A : Fin n → Finset (Fin m)} (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    {D S H : Finset (Fin n)} {B U V : Finset (Fin m)} {K L E : ℚ}
    (ks : K = -1 ∨ (K = L ∧ 0 ≤ L ∧ twice D H = 0))
    (co : is_ejr_cohesive_group A b 4 H) (hs : H ⊆ S)
    (x : (n:ℚ) ≤ (a:ℚ) * fresh D H) (ok : ready A D B)
    (bu : B ⊆ U) (uv : U ⊆ V) (bound : U.card*n ≤ B.card*n + ((S \ H) \ D).card*a)
    (jr : holds A a 1 (S \ H) U) (top : holds A b 4 (S \ H) V)
    (pay : affords A a b K (E+(a:ℚ)*twice D H) D (S \ H) B V) : result A a b L E D S B := by
  obtain ⟨U',W,u',uw,vw,wcost,newjr,sz,inc⟩ := refresh co hs x 3 bu uv bound jr
  have doneAll (i) (h : i ∈ H) : 4 ≤ (A i ∩ W).card := by have := inc i h; omega
  have k0 : -1 ≤ K := by rcases ks with e|⟨e,k,_⟩ <;> linarith
  have f : K = -1 ∨ twice D H = 0 := ks.imp_right fun h => h.2.2
  have gain := fullPay (a := a) co f doneAll
  have bill := affordableAdd lo hi k0 (onward ok (bu.trans uv)) hs vw sz pay gain
  refine ⟨U',W,u',uw,wcost,newjr,combine top vw doneAll,?_⟩
  rcases ks with e|⟨e,_,_⟩
  · exact .inr (e ▸ bill)
  · exact .inl (e ▸ bill)

private lemma finishMark {A : Fin n → Finset (Fin m)} (hn : 0 < n)
    (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    {D S H : Finset (Fin n)} {B U V : Finset (Fin m)} {K L E : ℚ}
    (kn : 0 ≤ K) (kl : K ≤ L)
    (prices : ∀ G ⊆ S, is_ejr_cohesive_group A b 4 G → (n:ℚ) ≤ price a b K D G)
    (co : is_ejr_cohesive_group A b 4 H) (hs : H ⊆ S)
    (eq : price a b K D H = n)
    (x : (n:ℚ) ≤ (a:ℚ) * fresh D H) (ok : ready A D B)
    (bu : B ⊆ U) (uv : U ⊆ V) (bound : U.card*n ≤ B.card*n + ((S \ H) \ D).card*a)
    (jr : holds A a 1 (S \ H) U)
    (pay : affords A a b K (E+(a:ℚ)*twice D H) D (S \ H) B V) : result A a b L E D S B := by
  obtain ⟨U',W,u',uw,vw,wcost,newjr,sz,inc⟩ := refresh co hs x 1 bu uv bound jr
  have dv := onward ok (bu.trans uv)
  have gain := markPay lo hi kn co dv eq inc
  have bill := affordableAdd lo hi (by linarith : -1 ≤ K) dv hs vw sz pay gain
  obtain ⟨T,wt,top,bk⟩ := priced A hn lo hi kn prices (onward dv vw) bill
  exact ⟨U',T,u',uw.trans wt,wcost,newjr,top,transfer A kn kl bk⟩

private lemma solve (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (ha : 0 < a) (lo : 3*a ≤ b) (hi : b ≤ 4*a)
    (D S : Finset (Fin n)) (B : Finset (Fin m)) (ok : ready A D B)
    (L E : ℚ) (ln : 0 ≤ L) (bd : bounded A a b L D S) : result A a b L E D S B := by
  induction S using Finset.strongInductionOn generalizing L E with
  | _ S ih =>
    by_cases unpriced : ∃ H ⊆ S, is_ejr_cohesive_group A b 4 H ∧ twice D H = 0 ∧
        price a b 0 D H < (n:ℚ)
    · obtain ⟨H,hs,co,z,poor⟩ := unpriced
      have x := freshEnough ha lo hi co poor
      have strict : S \ H ⊂ S :=
        ⟨sdiff_subset,fun h => (smaller hn hs (by decide) co).not_ge (card_le_card h)⟩
      have back : bounded A a b L D (S \ H) :=
        fun G g => bd G (g.trans sdiff_subset)
      obtain ⟨U,V,bu,uv,bound,jr,top,pay⟩ :=
        ih _ strict L (E+(a:ℚ)*twice D H) ln back
      rcases pay with pos|neg
      · exact finishFull lo hi (.inr ⟨rfl,ln,z⟩) co hs x ok bu uv bound jr top pos
      · exact finishFull lo hi (.inl rfl) co hs x ok bu uv bound jr top neg
    obtain ⟨K,kn,kl,localBd,pivot⟩ := chooseRate A ha L ln D S bd
    have prices (G) (g : G ⊆ S) (c : is_ejr_cohesive_group A b 4 G) :
        (n:ℚ) ≤ price a b K D G := by
      by_cases z : 0 < twice D G
      · exact localBd G g c z
      have e : twice D G = 0 := le_antisymm (le_of_not_gt z) (by unfold twice; positivity)
      have p : (n:ℚ) ≤ price a b 0 D G :=
        le_of_not_gt fun no => unpriced ⟨G,g,c,e,no⟩
      simpa [price,e] using p
    by_cases k0 : K = 0
    · subst K
      obtain ⟨U,bu,bound,jr,cost⟩ := coverJR A hn lo hi D S B ok E
      obtain ⟨V,uv,top,bk⟩ := priced A hn lo hi kn prices (onward ok bu) cost
      exact ⟨U,V,bu,uv,bound,jr,top,transfer A kn kl bk⟩
    obtain ⟨H,hs,co,z,eq⟩ := pivot.resolve_left k0
    have poor : price a b 0 D H < (n:ℚ) := by
      have pos := mul_pos (mul_pos (lt_of_le_of_ne kn (Ne.symm k0))
        (Nat.cast_pos.mpr ha : 0 < (a:ℚ))) z
      unfold price at eq ⊢
      linarith only [pos,eq]
    have x := freshEnough ha lo hi co poor
    have strict : S \ H ⊂ S :=
      ⟨sdiff_subset,fun h => (smaller hn hs (by decide) co).not_ge (card_le_card h)⟩
    have back : bounded A a b K D (S \ H) := fun G g => localBd G (g.trans sdiff_subset)
    obtain ⟨U,V,bu,uv,bound,jr,top,pay⟩ :=
      ih _ strict K (E+(a:ℚ)*twice D H) kn back
    rcases pay with pos|neg
    · exact finishMark hn lo hi kn kl prices co hs eq x ok bu uv bound jr pos
    · exact finishFull lo hi (.inl rfl) co hs x ok bu uv bound jr top neg
end EJRFlex

open Finset

theorem ejr_four_high_credit_preservation {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (lo : 3*a ≤ b) (hi : b < 4*a)
    (S D : Finset (Fin n)) (B : Finset (Fin m)) (ds : D ⊆ S)
    (cost : B.card*n ≤ D.card*a) (full : ∀ i ∈ D, 2 ≤ (A i ∩ B).card) :
    ∃ U V : Finset (Fin m), B ⊆ U ∧ U ⊆ V ∧
      U.card*n ≤ B.card*n + (S \ D).card*a ∧
      V.card*n + (∑ i ∈ S, let v := (A i ∩ V).card; if b < (v+1)*a then 0 else b-v*a) ≤ S.card*b ∧
      (∀ G ⊆ S, is_ejr_cohesive_group A a 1 G → ∃ i ∈ G, 1 ≤ (A i ∩ U).card) ∧
      (∀ G ⊆ S, is_ejr_cohesive_group A b 4 G → ∃ i ∈ G, 4 ≤ (A i ∩ V).card) := by
  obtain ⟨U,V,bu,uv,bc,jr,top,pay⟩ := EJRFlex.solve A hn ha lo hi.le D S B full
    (2*(n:ℚ)) 0 (by positivity) (EJRFlex.initialBound A ha lo D S)
  have ok := EJRFlex.onward (A := A) (D := D) full (bu.trans uv)
  refine ⟨U,V,bu,uv,bc,?_,jr,top⟩
  rcases pay with h | h
  · exact EJRFlex.totalBudget A lo hi ds cost ok (by linarith [Nat.cast_nonneg (α := ℚ) n]) h
  · exact EJRFlex.totalBudget A lo hi ds cost ok le_rfl h
