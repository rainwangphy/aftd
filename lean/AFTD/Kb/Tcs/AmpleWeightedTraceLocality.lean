import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleRelativeIntegerProjectionWeights
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# ample_weighted_trace_locality

Topic: learning   Node: 26a0b193b92d

Provenance: original. Related work: OP-4774, IN-3821. Local criterion for the saturated part of arXiv:2612.41877 Question 5.2. Theorem 4.1 there concerns deterministic roots already supported on full cubes. Here no restriction is placed on the support words. The comparison table uses the signed projection identities of ample_relative_integer_projection_weights for OP-4584.

Let C be a finite ample class of Boolean words on a finite type X with decidable equality, of VC dimension at most d. Fix a query Y. Assign nonnegative rational weights to pairs (S,w) of a subset of X and an arbitrary Boolean word on X, with zero weight for |S|>d. Suppose for every Z contained in Y of size at most d+1 and every Boolean word p the sum over messages S contained in Z and words w agreeing with p on Z is exactly one if some member of C agrees with p on Z and zero otherwise. Then the same equations hold on Y.
-/

set_option maxHeartbeats 700000
namespace TraceMoment
open Finset AmpleInterp
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def mass (a : Finset X → Word X → ℚ) (S : Finset X) : Lin X where
  toFun g := ∑ w : Word X, a S w * g w
  map_add' g h := by simp [mul_add, sum_add_distrib]
  map_smul' c g := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun w _ => mul_left_comm _ _ _)

def part (L : Finset X → Lin X) (Y T : Finset X) : Lin X :=
  ∑ S ∈ Y.powerset.filter (T ⊆ ·), L S

def exactOn (L : Finset X → Lin X) (Y T : Finset X) : Prop :=
  ∀ p : Word X, part L Y T (flag (Y \ T) p) = 0

variable {Y T Z : Finset X} {i : X} {L : Finset X → Lin X}

omit [Fintype X] in
lemma split (L : Finset X → Lin X) (Y T : Finset X) (i : X) :
    part L Y T = part L (Y.erase i) T + part L Y (insert i T) := by
  have h₁ : ((Y.powerset.filter (T ⊆ ·)).filter (fun S => i ∈ S)) =
      Y.powerset.filter (insert i T ⊆ ·) := by
    ext S
    simp only [mem_filter,insert_subset_iff]
    tauto
  have h₂ : ((Y.powerset.filter (T ⊆ ·)).filter (fun S => i ∉ S)) =
      (Y.erase i).powerset.filter (T ⊆ ·) := by
    ext S
    simp only [mem_filter,mem_powerset,subset_erase]
    tauto
  have h := sum_filter_add_sum_filter_not (Y.powerset.filter (T ⊆ ·)) (fun S => i ∈ S) L
  rw [h₁,h₂] at h
  exact (add_comm _ _).trans h |>.symm

omit [Fintype X] in
lemma eraseEq (_hi : i ∈ Y \ T) :
    (Y \ T).erase i = Y.erase i \ T ∧ (Y \ T).erase i = Y \ insert i T := by
  constructor <;> ext j <;> simp only [mem_erase,mem_sdiff,mem_insert] <;> tauto

lemma up (base : ∀ U ⊆ Y, exactOn L U ∅) (ht : T ⊆ Y) : exactOn L Y T := by
  induction T using Finset.induction_on generalizing Y with
  | empty => exact base _ Subset.rfl
  | @insert i T hi ih =>
    obtain ⟨hy,hs⟩ := insert_subset_iff.mp ht
    have a := ih base hs
    have hte : T ⊆ Y.erase i := fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction,hs hj⟩
    have b := ih (Y := Y.erase i) (fun U hu => base U (hu.trans (erase_subset _ _))) hte
    intro p
    have hit : i ∈ Y \ T := mem_sdiff.mpr ⟨hy,hi⟩
    have e : part L Y T (flag ((Y \ T).erase i) p) = 0 := by
      rw [← flip_eq (S := Y \ T) (p := p) hit,map_add,a p,a _,add_zero]
    rw [split L Y T i,LinearMap.add_apply,(eraseEq hit).1,b p,zero_add,
      ← (eraseEq hit).1,(eraseEq hit).2] at e
    exact e

lemma down (hy : ∀ i ∈ Y, ∀ T ⊆ Y.erase i, exactOn L (Y.erase i) T)
    (outside : ∀ T ⊆ Y, ∀ i ∈ Y \ T, ∃ p : Word X,
      ∀ q : Word X, (∀ j ∈ Y.erase i, q j = p j) →
        0 ≤ part L Y T (flag (Y \ T) q))
    (top : part L Y Y = 0) (ht : T ⊆ Y) : exactOn L Y T := by
  suffices aux : ∀ n : ℕ, ∀ U ⊆ Y, (Y \ U).card ≤ n → exactOn L Y U from
    aux _ T ht le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hu hn
    by_cases he : Y \ U = ∅
    · obtain rfl := Subset.antisymm hu (sdiff_eq_empty_iff_subset.mp he)
      intro p
      rw [top]
      rfl
    have edges : ∀ i ∈ Y \ U, ∀ p : Word X, part L Y U (flag ((Y \ U).erase i) p) = 0 := by
      intro i hi p
      obtain ⟨hy',hiu⟩ := mem_sdiff.mp hi
      have hle := (card_erase_lt_of_mem hi).trans_le hn
      rw [(eraseEq hi).2] at hle
      have b := ih _ hle (insert i U) (insert_subset_iff.mpr ⟨hy',hu⟩) le_rfl
      have c := hy i hy' U (fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction,hu hj⟩)
      rw [split L Y U i,LinearMap.add_apply,(eraseEq hi).1,c p,zero_add,
        ← (eraseEq hi).1,(eraseEq hi).2,b p]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨p,hp⟩ := outside U hu i hi
    have a := hp p (fun _ _ => rfl)
    have b := hp (Function.update p i (!p i))
      (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
    have e := edges i hi p
    rw [← flip_eq (S := Y \ U) (p := p) hi,map_add] at e
    have z : part L Y U (flag (Y \ U) p) = 0 := by linarith
    intro q
    exact change_property (P := (· = 0)) (fun x y h h' => by linarith)
      Subset.rfl edges (fun j hj hn' => (hn' hj).elim) z

lemma propagate_interval (d : ℕ)
    (base : ∀ Z ⊆ Y, Z.card ≤ d+1 → exactOn L Z ∅)
    (outside : ∀ Z ⊆ Y, d+1 < Z.card → ∀ T ⊆ Z, ∀ i ∈ Z \ T, ∃ p : Word X,
      ∀ q : Word X, (∀ j ∈ Z.erase i, q j = p j) → 0 ≤ part L Z T (flag (Z \ T) q))
    (top : ∀ Z ⊆ Y, d+1 < Z.card → part L Z Z = 0) :
    ∀ T ⊆ Y, exactOn L Y T := by
  suffices aux : ∀ n : ℕ, ∀ Z ⊆ Y, Z.card ≤ n → ∀ U ⊆ Z, exactOn L Z U from aux _ Y Subset.rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro Z hz hZ U hu
    exact up (fun A ha => base A (ha.trans hz) ((card_le_card ha).trans (by omega))) hu
  | succ n ih =>
    intro Z hz hZ U hu
    by_cases h : Z.card ≤ d+1
    · exact up (fun A ha => base A (ha.trans hz) ((card_le_card ha).trans h)) hu
    apply down _ (outside Z hz (not_le.mp h)) (top Z hz (not_le.mp h)) hu
    intro i hi
    exact ih (Z.erase i) ((erase_subset _ _).trans hz) (Nat.le_of_lt_succ
      ((card_erase_lt_of_mem hi).trans_le hZ))

end
end TraceMoment

namespace TraceMoment
open Finset AmpleInterp
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {C : Finset (Word X)} {d : ℕ} {a b : Finset X → Word X → ℚ}

lemma count_eq (a : Finset X → Word X → ℚ) (Z : Finset X) (p : Word X) :
    part (mass a) Z ∅ (flag Z p) =
      ∑ S ∈ Z.powerset, ∑ w : Word X, if ∀ i ∈ Z, w i = p i then a S w else 0 := by
  simp only [part,empty_subset,filter_true,LinearMap.sum_apply]
  refine sum_congr rfl (fun S _ => ?_)
  change (∑ w : Word X, a S w * flag Z p w) = _
  exact sum_congr rfl (fun w _ => by simp [flag])

def Legal (b : Finset X → Word X → ℚ) (C : Finset (Word X)) : Prop :=
  ∀ S w, b S w ≠ 0 → concept_class_shatters C S ∧
    ∀ u : Word X, (∀ i, i ∉ S → u i = w i) → u ∈ C

lemma model (h : is_ample_class C) :
    ∃ b : Finset X → Word X → ℚ, Legal b C ∧
      ∀ Z : Finset X, ∀ p : Word X, part (mass b) Z ∅ (flag Z p) =
        if ∃ v ∈ C, ∀ i ∈ Z, v i = p i then 1 else 0 := by
  obtain ⟨B,hB⟩ := dual_exists h
  let b := fun S w => weight B (fun _ => 0) w S
  have hb : Legal b C := by
    intro S w he
    have t := allowed hB dual_empty (v := w) (S := S) he
    exact ⟨t.2.1,t.2.2.1⟩
  refine ⟨b,hb,?_⟩
  intro Z p
  rw [count_eq]
  split_ifs with hp
  · obtain ⟨v,hv,he⟩ := hp
    have hq : ∀ w : Word X, (∀ i ∈ Z, w i = p i) ↔ (∀ i ∈ Z, w i = v i) :=
      fun w => ⟨fun u i hi => (u i hi).trans (he i hi).symm,
        fun u i hi => (u i hi).trans (he i hi)⟩
    simp_rw [hq]
    exact weight_proj hB dual_empty (empty_subset _) hv Z (by simp)
  · refine sum_eq_zero (fun S _ => sum_eq_zero (fun w _ => ?_))
    split
    · rename_i e
      by_contra hn
      exact hp ⟨w,(hb S w hn).2 w (fun _ _ => rfl),e⟩
    rfl

lemma diff_eval (a b : Finset X → Word X → ℚ) (Z : Finset X) (p : Word X) :
    part (mass a - mass b) Z ∅ (flag Z p) =
      part (mass a) Z ∅ (flag Z p) - part (mass b) Z ∅ (flag Z p) := by
  simp only [part,Pi.sub_apply,sum_sub_distrib,LinearMap.sub_apply]

lemma bound_top (bound : ∀ S, concept_class_shatters C S → S.card ≤ d)
    (ha : ∀ S, d < S.card → ∀ w, a S w = 0) (hb : Legal b C)
    (Z : Finset X) (hz : d+1 < Z.card) : part (mass a - mass b) Z Z = 0 := by
  apply sum_eq_zero
  intro S hs
  have e := (card_le_card (mem_filter.mp hs).2)
  have h : ∀ w, b S w = 0 := by
    intro w
    by_contra hn
    have := bound _ (hb _ w hn).1
    omega
  apply LinearMap.ext
  intro g
  change (∑ w : Word X, a S w * g w) - (∑ w : Word X, b S w * g w) = 0
  simp [ha S (by omega),h]

lemma nonneg_off (bound : ∀ S, concept_class_shatters C S → S.card ≤ d)
    (ha : ∀ S w, 0 ≤ a S w) (hb : Legal b C)
    (Z : Finset X) (hz : d+1 < Z.card) (T : Finset X) (_ht : T ⊆ Z)
    (i : X) (hi : i ∈ Z \ T) : ∃ p : Word X, ∀ q : Word X,
      (∀ j ∈ Z.erase i, q j = p j) → 0 ≤ part (mass a - mass b) Z T (flag (Z \ T) q) := by
  have miss : ¬concept_class_shatters C (Z.erase i) := by
    intro h
    have := bound _ h
    rw [card_erase_of_mem (mem_sdiff.mp hi).1] at this
    omega
  unfold concept_class_shatters at miss
  push Not at miss
  obtain ⟨m,hm⟩ := miss
  let p : Word X := fun j => if hj : j ∈ Z.erase i then m ⟨j,hj⟩ else false
  refine ⟨p,?_⟩
  intro q hq
  rw [part,LinearMap.sum_apply]
  refine sum_nonneg (fun S hs => ?_)
  have ht : T ⊆ S := (mem_filter.mp hs).2
  change 0 ≤ (∑ w : Word X, a S w * flag (Z \ T) q w) - ∑ w : Word X, b S w * flag (Z \ T) q w
  rw [← sum_sub_distrib]
  refine sum_nonneg (fun w _ => ?_)
  by_cases eq : ∀ j ∈ Z \ T, w j = q j
  · have zero : b S w = 0 := by
      by_contra ne
      let u : Word X := fun j => if j ∈ Z.erase i then q j else w j
      have hu : u ∈ C := by
        refine (hb S w ne).2 u ?_
        intro j hj
        by_cases e : j ∈ Z.erase i
        · exact (if_pos e : u j = q j).trans
            (eq j (mem_sdiff.mpr ⟨(mem_erase.mp e).2,fun h => hj (ht h)⟩)).symm
        exact if_neg e
      obtain ⟨j,hj⟩ := hm u hu
      apply hj
      simp only [u,if_pos j.property,hq _ j.property,p,dif_pos j.property]
    simp only [zero,flag,if_pos eq,mul_one,sub_zero]
    exact ha S w
  simp only [flag,if_neg eq,mul_zero,sub_zero,le_refl]

end
end TraceMoment

theorem ample_weighted_trace_locality {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (d : ℕ) (hC : is_ample_class C)
    (bound : ∀ S : Finset X, concept_class_shatters C S → S.card ≤ d)
    (Y : Finset X) (a : Finset X → (X → Bool) → ℚ)
    (ha : ∀ S w, 0 ≤ a S w) (hz : ∀ S, d < S.card → ∀ w, a S w = 0)
    (small : ∀ Z ⊆ Y, Z.card ≤ d+1 → ∀ p : X → Bool,
      (∑ S ∈ Z.powerset, ∑ w : X → Bool,
        if ∀ i ∈ Z, w i = p i then a S w else 0) =
          if ∃ v ∈ C, ∀ i ∈ Z, v i = p i then 1 else 0) :
    ∀ p : X → Bool, (∑ S ∈ Y.powerset, ∑ w : X → Bool,
      if ∀ i ∈ Y, w i = p i then a S w else 0) =
        if ∃ v ∈ C, ∀ i ∈ Y, v i = p i then 1 else 0 := by
  classical
  obtain ⟨b,hb,h⟩ := TraceMoment.model hC
  have base : ∀ Z ⊆ Y, Z.card ≤ d+1 → TraceMoment.exactOn
      (TraceMoment.mass a - TraceMoment.mass b) Z ∅ := by
    intro Z hZ hd p
    rw [Finset.sdiff_empty,TraceMoment.diff_eval,h,TraceMoment.count_eq,small Z hZ hd,sub_self]
  have e := TraceMoment.propagate_interval d base
    (fun Z _ => TraceMoment.nonneg_off bound ha hb Z)
    (fun Z _ => TraceMoment.bound_top bound hz hb Z) ∅ (Finset.empty_subset _)
  intro p
  have hp := e p
  rw [Finset.sdiff_empty,TraceMoment.diff_eval,h,TraceMoment.count_eq] at hp
  exact sub_eq_zero.mp hp
