import AFTD.Prelude
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# ample_class_layer_product

Topic: learning   Node: c2857f42062c

Provenance: helper lemma. OP-4774, IN-3821. Construction for the compression alternative of arXiv:2612.41877 Question 5.2. Generalizes the first-occurrence matching used for the centered construction in ample_compression_prescribed_empty to any nested sequence and sum constraint.

Let A(k) be an increasing sequence of ample Boolean classes on a finite type X with decidable equality, each of VC dimension at most k. For any finite type J with decidable equality and natural number d take words on J times X whose rows belong to some A(kᵢ) with sum of indices at most d. This class is ample of VC dimension at most d.
-/

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

namespace SuffixProduct

open Finset AmpleBlock
open scoped Classical
noncomputable section

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def Layer (A : ℕ → Finset (W X)) (d : ℕ) : Finset (W (J × X)) :=
  univ.filter fun w => ∃ k : J → ℕ, (∑ i, k i) ≤ d ∧
    ∀ i, (fun x => w (i,x)) ∈ A (k i)

variable {A : ℕ → Finset (W X)} {d : ℕ}

lemma mem_layer {v : W (J × X)} :
    v ∈ Layer A d ↔ ∃ k : J → ℕ, (∑ i, k i) ≤ d ∧ ∀ i, row v i ∈ A (k i) := by
  simp only [Layer, mem_filter, mem_univ, true_and]
  rfl

-- For a fixed query one pattern tests shattering simultaneously at all
-- levels through d. Use a missing pattern at the last failing level.
private lemma test_pattern (hm : Monotone A) (T : Finset X) (d : ℕ) :
    ∃ p : T → Bool, ∀ k ≤ d, ∀ w ∈ A k, (∀ x : T, w x.val = p x) →
      T ∈ lab (A k) := by
  have missing (n : ℕ) (h : T ∉ lab (A n)) :
      ∃ p : T → Bool, ∀ k ≤ n, ∀ w ∈ A k, (∀ x : T, w x.val = p x) →
        T ∈ lab (A k) := by
    have bad : ∃ p : T → Bool, ¬ ∃ w ∈ A n, ∀ x : T, w x.val = p x := by
      apply not_forall.mp
      exact fun e => h (mem_lab.mpr e)
    obtain ⟨p, hp⟩ := bad
    exact ⟨p, fun k hk w hw e => (hp ⟨w, hm hk hw, e⟩).elim⟩
  induction d with
  | zero =>
    by_cases h : T ∈ lab (A 0)
    · refine ⟨fun _ => false, ?_⟩
      intro k hk _ _ _
      rwa [show k = 0 by omega]
    exact missing 0 h
  | succ n ih =>
    by_cases h : T ∈ lab (A (n+1))
    · obtain ⟨p, hp⟩ := ih
      refine ⟨p, ?_⟩
      intro k hk w hw e
      by_cases le : k ≤ n
      · exact hp k le w hw e
      rwa [show k = n+1 by omega]
    exact missing (n+1) h

lemma layer_parts (hm : Monotone A) {S : Finset (J × X)}
    (hs : S ∈ lab (Layer A d)) :
    ∃ k : J → ℕ, (∑ i, k i) ≤ d ∧ ∀ i, part S i ∈ lab (A (k i)) := by
  choose p hp using fun i : J => test_pattern hm (part S i) d
  obtain ⟨v, hv, he⟩ := mem_lab.mp hs
    (fun y => p y.val.1 ⟨y.val.2, mem_part.mpr y.property⟩)
  obtain ⟨k, hk, hvk⟩ := mem_layer.mp hv
  refine ⟨k, hk, fun i => hp i (k i) ?_ (row v i) (hvk i) ?_⟩
  · exact (single_le_sum (f := k) (fun j _ => Nat.zero_le (k j)) (mem_univ i)).trans hk
  · exact fun x => he ⟨(i, x.val), mem_part.mp x.property⟩

lemma card_parts (S : Finset (J × X)) : S.card = ∑ i, (part S i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := univ)
    (f := Prod.fst) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  have eq : S.filter (fun y => y.1 = i) = (part S i).image (Prod.mk i) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy, e⟩ := mem_filter.mp hy
      rcases y with ⟨j, x⟩
      change j = i at e
      subst j
      exact mem_image.mpr ⟨x, mem_part.mpr hy, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_part.mp hx, rfl⟩
  rw [eq]
  exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)

theorem layer_bound (hm : Monotone A)
    (bd : ∀ k (T : Finset X), concept_class_shatters (A k) T → T.card ≤ k)
    (S : Finset (J × X)) (hs : concept_class_shatters (Layer A d) S) : S.card ≤ d := by
  obtain ⟨k, hk, h⟩ := layer_parts hm (mem_lab.mpr hs)
  rw [card_parts]
  exact (sum_le_sum (fun i _ => bd (k i) (part S i) (mem_lab.mp (h i)))).trans hk

-- Match labels to words separately at the level where each first occurs.
private def fresh {α : Type} [DecidableEq α] (F : ℕ → Finset α) : ℕ → Finset α
  | 0 => F 0
  | n+1 => F (n+1) \ F n

private lemma fresh_spec {α : Type} [DecidableEq α] {F : ℕ → Finset α}
    (hm : Monotone F) {a : α} {n : ℕ} :
    a ∈ fresh F n ↔ a ∈ F n ∧ ∀ j < n, a ∉ F j := by
  cases n with
  | zero => simp [fresh]
  | succ n =>
    rw [fresh, mem_sdiff]
    constructor
    · exact fun h => ⟨h.1, fun j hj hj' => h.2 (hm (Nat.le_of_lt_succ hj) hj')⟩
    exact fun h => ⟨h.1, h.2 n (Nat.lt_succ_self _)⟩

private lemma first_level {α : Type} [DecidableEq α] {F : ℕ → Finset α}
    (hm : Monotone F) {a : α} {k : ℕ} (h : a ∈ F k) :
    ∃ n ≤ k, a ∈ fresh F n := by
  have ex : ∃ n, a ∈ F n := ⟨k, h⟩
  exact ⟨Nat.find ex, Nat.find_min' ex h,
    (fresh_spec hm).mpr ⟨Nat.find_spec ex, fun _ lt => Nat.find_min ex lt⟩⟩

private lemma level_unique {α : Type} [DecidableEq α] {F : ℕ → Finset α}
    (hm : Monotone F) {a : α} {i j : ℕ}
    (hi : a ∈ fresh F i) (hj : a ∈ fresh F j) : i = j := by
  obtain ⟨h, hs⟩ := (fresh_spec hm).mp hi
  obtain ⟨g, gs⟩ := (fresh_spec hm).mp hj
  exact le_antisymm (le_of_not_gt (fun e => hs j e g)) (le_of_not_gt (fun e => gs i e h))

private lemma layer_code (hm : Monotone A) (ha : ∀ k, is_ample_class (A k)) :
    ∃ c : Finset X → W X, (∀ k, ∀ T ∈ lab (A k), c T ∈ A k) ∧
      ∀ i j, ∀ S ∈ lab (A i), ∀ T ∈ lab (A j), c S = c T → S = T := by
  let L := fun n => lab (A n)
  have ml : Monotone L := fun _ _ e => lab_mono (hm e)
  have count (n : ℕ) : (fresh L n).card = (fresh A n).card := by
    cases n with
    | zero => exact lab_card (ha 0)
    | succ k =>
      rw [fresh, fresh, card_sdiff_of_subset (ml (Nat.le_succ k)),
        card_sdiff_of_subset (hm (Nat.le_succ k))]
      exact congrArg₂ Nat.sub (lab_card (ha (k+1))) (lab_card (ha k))
  let e : ∀ n, ↥(fresh L n) ≃ ↥(fresh A n) := fun n => Finset.equivOfCardEq (count n)
  have pick (T : Finset X) :
      ∃ w : W X, ∀ n (h : T ∈ fresh L n), w = (e n ⟨T, h⟩).val := by
    by_cases t : ∃ n, T ∈ fresh L n
    · obtain ⟨k, hk⟩ := t
      refine ⟨(e k ⟨T, hk⟩).val, ?_⟩
      intro n hn
      have eq := level_unique ml hk hn
      subst n
      rfl
    exact ⟨fun _ => false, fun n h => (t ⟨n, h⟩).elim⟩
  choose c hc using pick
  have at_level (T : Finset X) (n : ℕ) (h : T ∈ fresh L n) : c T ∈ fresh A n := by
    rw [hc T n h]
    exact (e n ⟨T, h⟩).property
  refine ⟨c, ?_, ?_⟩
  · intro k T ht
    obtain ⟨n, le, hn⟩ := first_level ml ht
    exact hm le ((fresh_spec hm).mp (at_level T n hn)).1
  intro i j S hs T ht eq
  obtain ⟨n, _, hn⟩ := first_level ml hs
  obtain ⟨m, _, hm'⟩ := first_level ml ht
  have ne : n = m := level_unique hm (at_level S n hn)
    (show c S ∈ fresh A m by rw [eq]; exact at_level T m hm')
  subst m
  rw [hc S n hn, hc T n hm'] at eq
  have E : e n ⟨S, hn⟩ = e n ⟨T, hm'⟩ := Subtype.ext eq
  exact congrArg Subtype.val ((e n).injective E)

theorem layer_ample (J : Type) [Fintype J] [DecidableEq J] (d : ℕ)
    (hm : Monotone A) (ha : ∀ k, is_ample_class (A k)) :
    is_ample_class (Layer (J := J) A d) := by
  obtain ⟨w, hw⟩ := (ha 0).1
  apply ample_of_le
  · refine ⟨fun y => w y.2, mem_layer.mpr ⟨fun _ => 0, ?_, fun _ => hw⟩⟩
    simp
  obtain ⟨c, hc, hinj⟩ := layer_code hm ha
  let encode : Finset (J × X) → W (J × X) := fun S y => c (part S y.1) y.2
  apply card_le_card_of_injOn encode
  · intro S hs
    obtain ⟨k, hk, h⟩ := layer_parts hm (S := S) (d := d) hs
    exact mem_layer.mpr ⟨k, hk, fun i => hc _ _ (h i)⟩
  intro S hs T ht eq
  obtain ⟨k, _, h⟩ := layer_parts hm (S := S) (d := d) hs
  obtain ⟨l, _, g⟩ := layer_parts hm (S := T) (d := d) ht
  have rows (i : J) : part S i = part T i := by
    apply hinj (k i) (l i) _ (h i) _ (g i)
    funext x
    exact congrFun eq (i, x)
  apply Finset.ext
  rintro ⟨i, x⟩
  rw [← mem_part, ← mem_part, rows i]

theorem layer (J : Type) [Fintype J] [DecidableEq J] (d : ℕ)
    (hm : Monotone A) (ha : ∀ k, is_ample_class (A k))
    (bd : ∀ k (T : Finset X), concept_class_shatters (A k) T → T.card ≤ k) :
    is_ample_class (Layer (J := J) A d) ∧
      ∀ S, concept_class_shatters (Layer (J := J) A d) S → S.card ≤ d :=
  ⟨layer_ample J d hm ha, layer_bound hm bd⟩

end
end SuffixProduct

theorem ample_class_layer_product {X : Type} [Fintype X] [DecidableEq X]
    (J : Type) [Fintype J] [DecidableEq J] (d : ℕ) (A : ℕ → Finset (X → Bool))
    (hm : Monotone A) (ha : ∀ k, is_ample_class (A k))
    (hb : ∀ k (T : Finset X), concept_class_shatters (A k) T → T.card ≤ k) :
    is_ample_class (SuffixProduct.Layer (J := J) A d) ∧
    ∀ S, concept_class_shatters (SuffixProduct.Layer (J := J) A d) S → S.card ≤ d := by
  exact SuffixProduct.layer J d hm ha hb
