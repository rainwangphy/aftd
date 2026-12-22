import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOneException
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# half_bundle_lottery_deletion_weights

Topic: fair_division   Node: 941caa1e4568

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1. Uses the assignment rounding of half_bundle_lottery_one_exception and a weighted bound for each prefix of the service order.

For any finite numbers of goods and agents, let each agent have a nonnegative monotone valuation, a prescribed lottery on requests, and a nonnegative entitlement bounding the probability of requesting each good. The entitlements sum to at most one. Give each agent its own nonnegative weights on goods and fix a rate c between zero and one inclusive. For every positive-probability request S of agent i, after deleting any subset of S of weight less than c under i’s weights, the remaining goods must contain a set worth at least half of S to i and of weight at most one under every other agent’s weights. Then a lottery preserves every request distribution, assigns disjoint subsets of requests and achieves at least half of each requested value with conditional probability at least c.
-/

noncomputable section
namespace HalfSlots
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 1600000
variable {m n : ℕ}

def mass (c b : ℝ) (k : ℕ) : ℝ := min c ((k:ℝ)*b)
def step (c b : ℝ) (k : ℕ) : ℝ := mass c b (k+1) - mass c b k

lemma step_nn (c : ℝ) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : 0 ≤ step c b k := by
  apply sub_nonneg.mpr
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hb)

lemma step_le (c : ℝ) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : step c b k ≤ b := by
  unfold step mass
  push_cast
  rcases le_total c ((k:ℝ)*b) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left c (((k:ℝ)+1)*b)]
  rw [min_eq_right h]
  linarith [min_le_right c (((k:ℝ)+1)*b)]

lemma step_sum {c : ℝ} (hc : 0 ≤ c) (b : ℝ) (n : ℕ) :
    ∑ k : Fin n, step c b k.val = mass c b n := by
  rw [Fin.sum_univ_eq_sum_range (step c b)]
  unfold step
  rw [sum_range_sub (mass c b)]
  simp [mass,hc]

lemma integral (n : ℕ) (p u : Price m) (g : ℕ → ℝ) {b c : ℝ}
    (hp : p ∈ Lottery ℝ (Bundle m)) (hc : 0 ≤ c)
    (hg : Antitone g)
    (h : ∀ k, (∑ S, if g k < u S then c * p S else 0) ≤ (k:ℝ)*b) :
    c * (∑ S, u S * p S) ≤ c*g n + ∑ k : Fin n, step c b k.val * (g k.val - g n) := by
  let L := fun k => ∑ S, max (u S - g k) 0 * (c * p S)
  have ht (k : ℕ) : (∑ S, if g k < u S then c * p S else 0) ≤ mass c b k := by
    refine le_min ?_ (h k)
    calc
      _ ≤ ∑ S, c * p S := sum_le_sum fun S _ => by
        split
        · exact le_rfl
        exact mul_nonneg hc (hp.1 S)
      _ = c := by rw [← mul_sum,hp.2,mul_one]
  have h0 : L 0 = 0 := by
    refine sum_eq_zero fun S _ => ?_
    rcases le_or_gt (u S) (g 0) with hS|hS
    · rw [max_eq_right (sub_nonpos.mpr hS),zero_mul]
    have hS0 := single_le_sum (f:=fun T => if g 0 < u T then c*p T else 0)
      (fun T _ => by split; exact mul_nonneg hc (hp.1 T); exact le_rfl) (mem_univ S)
    have hs := hS0.trans (h 0)
    simp only [if_pos hS,Nat.cast_zero,zero_mul] at hs
    rw [le_antisymm hs (mul_nonneg hc (hp.1 S)),mul_zero]
  have inc (k : ℕ) :
      L (k+1) ≤ L k + mass c b (k+1) * (g k - g (k+1)) := by
    have hkk := hg (Nat.le_succ k)
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (ht (k+1)) (sub_nonneg.mpr hkk)))
    unfold L
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    by_cases hs : g (k+1) < u S
    · rw [if_pos hs,max_eq_left (sub_nonneg.mpr hs.le)]
      linarith only [mul_le_mul_of_nonneg_right (le_max_left (u S - g k) 0)
        (mul_nonneg hc (hp.1 S))]
    rw [if_neg hs,max_eq_right (sub_nonpos.mpr (not_lt.mp hs)),
      max_eq_right (sub_nonpos.mpr ((not_lt.mp hs).trans hkk))]
    simp
  have aux (r : ℕ) :
      L r + mass c b r * (g r - g n) ≤ ∑ k ∈ range r, step c b k * (g k - g n) := by
    induction r with
    | zero => simp [h0,mass,hc]
    | succ r ih =>
      rw [sum_range_succ]
      unfold step at *
      linarith only [ih,inc r]
  rw [Fin.sum_univ_eq_sum_range (fun k => step c b k * (g k - g n))]
  refine le_trans ?_ (add_le_add le_rfl (show L n ≤ _ by simpa using aux n))
  have e : c*g n = ∑ S, c*g n*p S := by rw [← mul_sum,hp.2,mul_one]
  rw [e,mul_sum]
  unfold L
  rw [← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (le_max_left (u S - g n) 0)
    (mul_nonneg hc (hp.1 S))]

end HalfSlots
end

noncomputable section
namespace HalfSlots
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 1600000
variable {m n : ℕ}

def cheap (t : Fin n → Fin m → ℝ) (i : Fin n) (A : Bundle m) : Prop :=
  ∀ j, j ≠ i → ∑ e ∈ A, t j e ≤ 1

lemma bounds (F u p : Price m) (t : Fin n → Fin m → ℝ) (i : Fin n) {b c : ℝ}
    (ht : ∀ e, 0 ≤ t i e) (hb : 0 ≤ b)
    (hp : p ∈ Lottery ℝ (Bundle m)) (hl : ∀ e, (∑ S, if e ∈ S then p S else 0) ≤ b)
    (hf : ∀ A, 0 ≤ F A)
    (hw : ∀ S T, 0 < p S → T ⊆ S → (∑ e ∈ T, t i e) < c →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ cheap t i A ∧ u S ≤ F A) :
    ∃ g : ℕ → ℝ, (∀ k, 0 ≤ g k) ∧ Antitone g ∧
      (∀ (k : ℕ) U, (∑ e ∈ U, t i e) ≤ (k:ℝ) →
        ∃ A, Disjoint A U ∧ cheap t i A ∧ g k ≤ F A) ∧
      ∀ k, (∑ S, if g k < u S then c*p S else 0) ≤ (k:ℝ)*b := by
  classical
  have possible (U : Bundle m) :
      ∃ A, Disjoint A U ∧ cheap t i A ∧
        ∀ B, Disjoint B U → cheap t i B → F B ≤ F A := by
    let R := univ.filter fun A => Disjoint A U ∧ cheap t i A
    have hR : R.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp,by simp [cheap]⟩⟩
    obtain ⟨A,ha,ha'⟩ := exists_max_image R F hR
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ha
    exact ⟨A,h₁,h₂,fun B h₃ h₄ => ha' B (mem_filter.mpr ⟨mem_univ _,h₃,h₄⟩)⟩
  choose a ha ha' haF using possible
  have worst (k : ℕ) :
      ∃ U : Bundle m, (∑ e ∈ U, t i e) ≤ (k:ℝ) ∧
        ∀ T, (∑ e ∈ T, t i e) ≤ (k:ℝ) → F (a U) ≤ F (a T) := by
    let R := univ.filter fun T : Bundle m => (∑ e ∈ T, t i e) ≤ (k:ℝ)
    have hR : R.Nonempty := ⟨∅,by simp [R]⟩
    obtain ⟨U,hu,hu'⟩ := exists_min_image R (fun T => F (a T)) hR
    exact ⟨U,(mem_filter.mp hu).2, fun T h => hu' T (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  choose U hU hU' using worst
  refine ⟨fun k => F (a (U k)),fun k => hf _,?_,
    fun k T h => ⟨a T,ha _,ha' _,hU' k T h⟩,?_⟩
  · intro k l hkl
    exact hU' l (U k) ((hU k).trans (Nat.cast_le.mpr hkl))
  intro k
  calc
    _ ≤ ∑ S, ∑ e ∈ U k, t i e * (if e ∈ S then p S else 0) := by
      refine sum_le_sum fun S _ => ?_
      have hnn : 0 ≤ ∑ e ∈ U k, t i e * (if e ∈ S then p S else 0) := by
        refine sum_nonneg fun e _ => mul_nonneg (ht _) ?_
        split
        · exact hp.1 _
        exact le_rfl
      split
      · next hs =>
          rcases (hp.1 S).eq_or_lt with h0|h0
          · simpa only [← h0,mul_zero] using hnn
          have blocked : c ≤ ∑ e ∈ U k ∩ S, t i e := by
            by_contra! h
            obtain ⟨A,hA,hD,hC,hF⟩ := hw S (U k ∩ S) h0 inter_subset_right h
            have hd : Disjoint A (U k) :=
              disjoint_left.mpr fun e he he' =>
                disjoint_left.mp hD he (mem_inter.mpr ⟨he',hA he⟩)
            exact hs.not_ge (hF.trans (haF _ A hd hC))
          refine le_trans (mul_le_mul_of_nonneg_right blocked h0.le) ?_
          simp only [sum_mul,mul_ite,mul_zero,← sum_filter]
          rw [show (U k).filter (fun e => e ∈ S) = U k ∩ S by ext; simp]
      exact hnn
    _ ≤ (∑ e ∈ U k, t i e)*b := by
      rw [sum_comm,sum_mul]
      refine sum_le_sum fun e _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hl e) (ht e)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hU k) hb
end HalfSlots
end

noncomputable section
namespace HalfSlots
open Finset HalfMenus HalfReserve
set_option maxHeartbeats 1600000
variable {m n : ℕ}

def index (a : Fin n → Option (Fin n)) (i : Fin n) : ℕ :=
  match a i with
  | none => n
  | some k => k.val

lemma late {a : Fin n → Option (Fin n)} (ha : valid a) (R : Finset (Fin n))
    (hR : R.Nonempty) : ∃ i ∈ R, R.card - 1 ≤ index a i := by
  by_contra! h
  have hcard : R.card ≤ n := by simpa using card_le_univ R
  have small (i : Fin n) (hi : i ∈ R) : index a i < n := (h i hi).trans_le (by omega)
  have ht : R.card ≤ (range (R.card - 1)).card := by
    apply card_le_card_of_injOn (index a)
    · exact fun i hi => mem_range.mpr (h i hi)
    intro i hi j hj he
    have si := small i hi
    have sj := small j hj
    cases e : a i with
    | none => simp [index,e] at si
    | some k =>
      cases d : a j with
      | none => simp [index,d] at sj
      | some l =>
        have eq : k = l := Fin.ext (by simpa [index,e,d] using he)
        subst l
        exact ha i j k e d
  rw [card_range] at ht
  have := card_pos.mpr hR
  omega

lemma arrange (F : Fin n → Price m) (t : Fin n → Fin m → ℝ) (g : Fin n → ℕ → ℝ)
    (h : ∀ i (k : ℕ) U, (∑ e ∈ U, t i e) ≤ (k:ℝ) →
      ∃ A, Disjoint A U ∧ cheap t i A ∧ g i k ≤ F i A)
    {a : Fin n → Option (Fin n)} (ha : valid a) (R : Finset (Fin n)) :
    ∃ X : Fin n → Bundle m, (∀ i ∈ R, cheap t i (X i) ∧ g i (index a i) ≤ F i (X i)) ∧
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (X i) (X j) := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hR|hR
    · exact ⟨fun _ => ∅,by simp [hR]⟩
    obtain ⟨i,hi,hk⟩ := late ha R hR
    obtain ⟨X,hX,hdis⟩ := ih (R.erase i) (erase_ssubset hi)
    let U := (R.erase i).biUnion X
    have hU : (∑ e ∈ U, t i e) ≤ (index a i:ℝ) := by
      unfold U
      rw [sum_biUnion (fun j hj l hl hne => hdis j hj l hl hne)]
      calc
        _ ≤ ∑ _j ∈ R.erase i, (1:ℝ) :=
          sum_le_sum fun j hj => (hX j hj).1 i (mem_erase.mp hj).1.symm
        _ = ((R.card - 1:ℕ):ℝ) := by simp [card_erase_of_mem hi]
        _ ≤ _ := Nat.cast_le.mpr hk
    obtain ⟨A,hAU,hAc,hAg⟩ := h i (index a i) U hU
    have hd (j) (hj : j ∈ R) (hne : j ≠ i) : Disjoint A (X j) :=
      disjoint_left.mpr fun e he hje =>
        disjoint_left.mp hAU he (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,hje⟩)
    refine ⟨fun j => if j = i then A else X j,?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j; simpa using And.intro hAc hAg
      simpa [he] using hX j (mem_erase.mpr ⟨he,hj⟩)
    intro j hj l hl hne
    by_cases he : j = i
    · subst j; simpa [hne.symm] using hd l hl hne.symm
    by_cases he' : l = i
    · subst l; simpa [he] using (hd j hj he).symm
    simpa [he,he'] using hdis j (mem_erase.mpr ⟨he,hj⟩) l (mem_erase.mpr ⟨he',hl⟩) hne
end HalfSlots
end

open Finset
set_option maxHeartbeats 2200000

theorem half_bundle_lottery_deletion_weights
    {n m : ℕ} (b : Fin n → ℝ) (v p : Fin n → Finset (Fin m) → ℝ)
    (t : Fin n → Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hs : (∑ i, b i) ≤ 1)
    (hv : ∀ i, is_monotone_valuation (v i))
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (ht : ∀ i e, 0 ≤ t i e)
    (hw : ∀ i S T, 0 < p i S → T ⊆ S → (∑ e ∈ T, t i e) < c →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∀ j, j ≠ i → ∑ e ∈ A, t j e ≤ 1) ∧
        v i S ≤ 2 * v i A) :
    half_bundle_lottery v p c := by
  classical
  refine HalfMenus.access v p hv hp c hc hc' ?_
  intro w
  let u i := HalfMenus.uplift (v i) (p i) (w i)
  let F i := HalfMenus.gain (v i) (w i)
  have ok (i S T) (hS : 0 < p i S) (hT : T ⊆ S) (h : (∑ e ∈ T, t i e) < c) :
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ HalfSlots.cheap t i A ∧ u i S ≤ F i A := by
    obtain ⟨A,ha,hd,ht',he⟩ := hw i S T hS hT h
    refine ⟨A,ha,hd,ht',?_⟩
    have hh := HalfMenus.paid (v i) (w i) A S (by rw [inter_eq_right.mpr ha]; exact he)
    unfold u HalfMenus.uplift
    rw [if_pos hS]
    exact max_le (sub_le_sub hh (le_refl (HalfMenus.reward (v i) (w i) ∅))) (HalfMenus.gain_nn (hv i) (w i) A)
  choose g hg0 hg hg' htail using fun i =>
    HalfSlots.bounds (F i) (u i) (p i) t i (ht i) (hb i) (hp i) (hl i)
      (HalfMenus.gain_nn (hv i) (w i)) (ok i)
  let f := fun i (k : Fin n) => g i k.val - g i n
  let x := fun i (k : Fin n) => HalfSlots.step c (b i) k.val
  have hr (i) : ∑ k, x i k ≤ 1 := by
    unfold x
    rw [HalfSlots.step_sum hc]
    exact (min_le_left _ _).trans hc'
  have hcol (k : Fin n) : ∑ i, x i k ≤ 1 :=
    (sum_le_sum fun i _ => HalfSlots.step_le c (hb i) k.val).trans hs
  obtain ⟨a,ha,hscore⟩ := HalfReserve.round_pay f x
    (fun i k => HalfSlots.step_nn c (hb i) k.val) hr hcol
  obtain ⟨X,hX,hD⟩ := HalfSlots.arrange F t g hg' ha univ
  refine ⟨X,fun i j => hD i (mem_univ _) j (mem_univ _),?_⟩
  calc
    _ ≤ (∑ i, c * g i n) + HalfReserve.revenue f x := by
      unfold HalfReserve.revenue
      rw [mul_sum,← sum_add_distrib]
      exact sum_le_sum fun i _ =>
        HalfSlots.integral n (p i) (u i) (g i) (hp i) hc (hg i) (htail i)
    _ ≤ (∑ i, c * g i n) + HalfReserve.score f a := add_le_add le_rfl hscore
    _ ≤ _ := by
      unfold HalfReserve.score
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      refine le_trans ?_ (hX i (mem_univ _)).2
      have hx := mul_le_of_le_one_left (hg0 i n) hc'
      cases he : a i with
      | none => simpa [HalfSlots.index,he,HalfReserve.worth] using hx
      | some k =>
        simp only [HalfSlots.index,he,HalfReserve.worth,f]
        linarith only [hx]
