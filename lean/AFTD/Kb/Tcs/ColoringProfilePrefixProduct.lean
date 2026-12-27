import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# coloring_profile_prefix_product

Topic: information   Node: 13feca05640b

Provenance: helper lemma. OP-4256, IN-2886. For coloring_profile_one_extra_row on the route to coloring_profile_nested_shared_optimum. Uses the whole-row deletion method of OP-3937 and the signed independence polynomial of arXiv:2612.27023 Theorem IV.13. Closure of normalized prefix comparisons under the entrywise products arising from disjoint components outside a largest row. See 83178 and 83182.

For z>0 and four vectors r,s,p,q on Fin a bounded below by z, suppose s is antitone and s dominates r and q dominates p in the sense of ColoringLift.dominates. Then the vector with entries s i times q i divided by z dominates the vector with entries r i times p i divided by z. Domination allows a nonpositive target slack. Otherwise both slacks are positive and the target prefix sums divided by its slack dominate the source sums on arbitrary subsets of the corresponding sizes divided by its slack. Slack means one minus the sum of all entries.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace ColoringLift
open Finset
noncomputable section

variable {a : ℕ}

def first (a k : ℕ) := univ.filter (fun j : Fin a => j.val < k)

def slack (r : Fin a → ℝ) := 1 - ∑ i, r i

def dominates (r s : Fin a → ℝ) : Prop :=
  slack s ≤ 0 ∨ (0 < slack r ∧ ∀ U : Finset (Fin a),
    slack s * (∑ i ∈ U, r i) ≤ slack r * ∑ j ∈ first a U.card, s j)

def boost (r : Fin a → ℝ) (P : Finset (Fin a)) (u : ℝ) (i : Fin a) :=
  r i + if i ∈ P then u * r i else 0

lemma sum_boost (r : Fin a → ℝ) (P U : Finset (Fin a)) (u : ℝ) :
    (∑ i ∈ U, boost r P u i) = (∑ i ∈ U, r i) + u * ∑ i ∈ U ∩ P, r i := by
  have e : U.filter (fun i => i ∈ P) = U ∩ P := by ext; simp
  simp only [boost,sum_add_distrib,← sum_filter,e,mul_sum]

lemma slack_boost (r : Fin a → ℝ) (P : Finset (Fin a)) (u : ℝ) :
    slack (boost r P u) = slack r - u * ∑ i ∈ P, r i := by
  rw [slack,sum_boost,univ_inter,slack,sub_add_eq_sub_sub]

lemma positive {r : Fin a → ℝ} (h : ∀ j, 0 ≤ r j) (P : Finset (Fin a))
    {u : ℝ} (hu : 0 ≤ u) (j) : 0 ≤ boost r P u j := by
  apply add_nonneg (h j)
  split
  · exact mul_nonneg hu (h j)
  exact le_rfl

end
end ColoringLift

open Finset ColoringLift in
theorem coloring_profile_prefix_boost {a : ℕ} {r s : Fin a → ℝ}
    (_hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (cmp : dominates r s) (P : Finset (Fin a)) {u : ℝ} (hu : 0 ≤ u) :
    dominates (boost r P u) (boost s (first a P.card) u) := by
  let Q := first a P.card
  let f := boost r P u
  let g := boost s Q u
  by_cases ok : slack g ≤ 0
  · exact Or.inl ok
  have gp := lt_of_not_ge ok
  have sp : 0 < slack s := by
    have h : 0 ≤ u * ∑ i ∈ Q, s i := mul_nonneg hu (sum_nonneg fun i _ => hs i)
    have e : slack g = slack s - u * ∑ i ∈ Q, s i := slack_boost s Q u
    linarith
  rcases cmp with no | ⟨rp,h⟩
  · exact (sp.not_ge no).elim
  have ratio : slack g * slack r ≤ slack s * slack f := by
    have hz := mul_le_mul_of_nonneg_left (h P) hu
    unfold f g Q
    rw [slack_boost,slack_boost]
    linarith only [hz]
  have fp : 0 < slack f :=
    pos_of_mul_pos_right ((mul_pos gp rp).trans_le ratio) sp.le
  refine Or.inr ⟨fp,?_⟩
  intro U
  let V := first a U.card
  have sub : first a (U ∩ P).card ⊆ V ∩ Q := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj'.trans_le (card_le_card inter_subset_left)⟩,
      mem_filter.mpr ⟨mem_univ _,hj'.trans_le (card_le_card inter_subset_right)⟩⟩
  have small := (h (U ∩ P)).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hs i) rp.le)
  have b : slack s * (∑ i ∈ U, f i) ≤ slack r * ∑ i ∈ V, g i := by
    unfold f g
    rw [sum_boost,sum_boost]
    have main : slack s * (∑ i ∈ U, r i) ≤ slack r * ∑ i ∈ V, s i := h U
    linarith only [main,mul_le_mul_of_nonneg_left small hu]
  have nonneg : 0 ≤ ∑ i ∈ V, g i := sum_nonneg fun i _ => positive hs Q hu i
  change slack g * (∑ i ∈ U, f i) ≤ slack f * ∑ i ∈ V, g i
  apply le_of_mul_le_mul_left _ sp
  linarith only [mul_le_mul_of_nonneg_left b gp.le,mul_le_mul_of_nonneg_right ratio nonneg]

namespace ColoringLift
open Finset
noncomputable section
variable {a : ℕ} {r s t : Fin a → ℝ}

lemma trans (h : dominates r s) (g : dominates s t) : dominates r t := by
  rcases g with ht|⟨sp,st⟩
  · exact Or.inl ht
  rcases h with no|⟨rp,rs⟩
  · exact (sp.not_ge no).elim
  by_cases ht : slack t ≤ 0
  · exact Or.inl ht
  refine Or.inr ⟨rp,fun U => ?_⟩
  have card : U.card ≤ a := by simpa using card_le_univ U
  have e : (first a U.card).card = U.card := by
    rw [first,Fin.card_filter_val_lt,min_eq_right card]
  have b := st (first a U.card)
  rw [e] at b
  apply le_of_mul_le_mul_left _ sp
  linarith only [mul_le_mul_of_nonneg_left (rs U) (lt_of_not_ge ht).le,
    mul_le_mul_of_nonneg_left b rp.le]

def busy (w : Fin a → ℝ) := univ.filter fun i => 1 < w i

lemma permuted (w : Fin a → ℝ) (σ : Equiv.Perm (Fin a)) (ord : Antitone (w ∘ σ))
    (i : Fin a) : i ∈ first a (busy w).card ↔ 1 < w (σ i) := by
  have e : (busy (w ∘ σ)).image σ = busy w := by
    ext j
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
    · intro h
      obtain ⟨k,rfl⟩ := σ.surjective j
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
  have eq : (busy w).card = (busy (w ∘ σ)).card := by rw [← e,card_image_of_injective _ σ.injective]
  rw [eq,first,mem_filter,and_iff_right (mem_univ i)]
  exact Tuple.lt_card_gt_iff_apply_gt_of_antitone ord

lemma lift_mult (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (cmp : dominates r s) (w : Fin a → ℝ) (hw : ∀ i, 1 ≤ w i) (σ : Equiv.Perm (Fin a))
    (ord : Antitone (w ∘ σ)) :
    dominates (fun i => r i * w i) (fun i => s i * w (σ i)) := by
  suffices aux : ∀ n : ℕ, ∀ v : Fin a → ℝ, (∀ i, 1 ≤ v i) → Antitone (v ∘ σ) →
      (busy v).card ≤ n → dominates (fun i => r i * v i) (fun i => s i * v (σ i)) from
    aux _ w hw ord le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv ho hn
    rcases (busy v).eq_empty_or_nonempty with e|ne
    · have all (j) : v j = 1 := by
        apply le_antisymm _ (hv j)
        by_contra! lt
        have hj : j ∈ busy v := mem_filter.mpr ⟨mem_univ _,lt⟩
        simp [e] at hj
      simpa only [all,mul_one] using cmp
    obtain ⟨j,hj,lo⟩ := exists_min_image (busy v) v ne
    have gt : 1 < v j := (mem_filter.mp hj).2
    have pos : 0 < v j := by linarith
    let f (i) := max 1 (v i / v j)
    have f1 (i) : 1 ≤ f i := le_max_left _ _
    have fo : Antitone (f ∘ σ) := fun i k le =>
      max_le_max le_rfl (div_le_div_of_nonneg_right (ho le) pos.le)
    have fb : busy f ⊂ busy v := by
      have impl (i) (hi : i ∈ busy f) : v j < v i := by
        have eq : 1 < max 1 (v i / v j) := (mem_filter.mp hi).2
        exact (one_lt_div pos).mp ((lt_max_iff.mp eq).resolve_left (lt_irrefl _))
      refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,gt.trans (impl i hi)⟩,?_⟩
      exact fun h1 => (lt_irrefl _) (impl j (h1 hj))
    have prev := ih _ ((card_lt_card fb).trans_le hn) f f1 fo le_rfl
    have go := coloring_profile_prefix_boost
      (fun i => mul_nonneg (hr i) ((zero_le_one' ℝ).trans (f1 i)))
      (fun i => mul_nonneg (hs i) ((zero_le_one' ℝ).trans (f1 (σ i))))
      prev (busy v) (sub_nonneg.mpr gt.le)
    have a1 (i) (x : ℝ) : x * f i + (if 1 < v i then (v j-1) * (x*f i) else 0) =
        x * v i := by
      by_cases hi : 1 < v i
      · have hi' := lo i (mem_filter.mpr ⟨mem_univ _,hi⟩)
        have eq : f i = v i / v j := max_eq_right ((one_le_div pos).mpr hi')
        rw [if_pos hi,eq]
        field_simp
        ring
      have eq := le_antisymm (le_of_not_gt hi) (hv i)
      have e : f i = 1 := max_eq_left ((div_le_one pos).mpr (eq.le.trans gt.le))
      rw [if_neg hi,e,eq,add_zero]
    have aa : boost (fun i => r i * f i) (busy v) (v j - 1) = fun i => r i * v i := by
      funext i
      simp only [boost,busy,mem_filter,mem_univ,true_and]
      exact a1 i _
    have bb : boost (fun i => s i * f (σ i)) (first a (busy v).card) (v j - 1) =
        fun i => s i * v (σ i) := by
      funext i
      simp only [boost,permuted v σ ho]
      exact a1 (σ i) _
    rwa [aa,bb] at go

end
end ColoringLift

open ColoringLift in
theorem coloring_profile_prefix_product {a : ℕ} {z : ℝ} (hz : 0 < z)
    {r s p q : Fin a → ℝ}
    (hr : ∀ i, z ≤ r i) (hs : ∀ i, z ≤ s i) (hp : ∀ i, z ≤ p i) (hq : ∀ i, z ≤ q i)
    (ord : Antitone s)
    (cr : dominates r s) (cp : dominates p q) :
    dominates (fun i => r i * p i / z) (fun i => s i * q i / z) := by
  let σ := Tuple.sort (fun i => -p i)
  have ps : Antitone (fun i => p (σ i)) := by
    intro i j le
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -p k) le)
  have cp' : dominates (p ∘ σ) q := by
    have e : slack (p ∘ σ) = slack p := by
      unfold slack
      rw [show ∑ i, (p ∘ σ) i = ∑ i, p i from Equiv.sum_comp σ p]
    unfold dominates
    rw [e]
    rcases cp with win|⟨pos,h⟩
    · exact Or.inl win
    refine Or.inr ⟨pos,fun U => ?_⟩
    have he := h (U.image σ)
    rw [Finset.sum_image σ.injective.injOn,Finset.card_image_of_injective _ σ.injective] at he
    exact he
  have b₁ := lift_mult (fun i => hz.le.trans (hr i)) (fun i => hz.le.trans (hs i))
    cr (fun i => p i / z) (fun i => (one_le_div hz).mpr (hp i)) σ
    (fun _ _ le => div_le_div_of_nonneg_right (ps le) hz.le)
  have b₂ := lift_mult (r := p ∘ σ) (fun i => hz.le.trans (hp (σ i))) (fun i => hz.le.trans (hq i))
    cp' (fun i => s i / z) (fun i => (one_le_div hz).mpr (hs i)) (Equiv.refl _)
    (fun _ _ le => div_le_div_of_nonneg_right (ord le) hz.le)
  have eq : (fun i => (p ∘ σ) i * (s i / z)) = fun i => s i * (p (σ i) / z) := by
    funext i
    simp only [Function.comp_apply]
    ring
  rw [eq] at b₂
  have eq' : (fun i => q i * (s (Equiv.refl _ i) / z)) = fun i => s i * q i / z := by
    funext i
    simp only [Equiv.refl_apply]
    ring
  rw [eq'] at b₂
  simpa only [← mul_div_assoc] using ColoringLift.trans b₁ b₂
