import AFTD.Prelude
import AFTD.Kb.Tcs.AmpleSuffixProjectionCertificate
import AFTD.Kb.Tcs.AmpleSaturatedQueryLocality
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# ample_suffix_block_compression

Topic: learning   Node: 50ec7b960769

Provenance: helper lemma. OP-4774, IN-3821. AFTD construction for the compression alternative of arXiv:2612.41877 Question 5.2. Positive side of the dependency bound. Experiments 100045, 100054 and 100055. Auxiliary trees and the core layers receive separate root maps. The check uses packed columns of the resulting labels and words.

On finite types X with decidable equality and nonempty finite J, embed copies of the explicit twenty-position class SuffixMatrix.exampleC by injections e indexed by J, with two distinct images meeting at most once. Translate the chosen center of each copy to zero and pad it by zeros. The union of these copies admits one decoder that always outputs a word of the union and covers every realized trace on every query using a subset of size at most four.
-/

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-!
Translate the center to zero, place one copy at a time, and pad by zeros.
In an incidence system with intersections of size at most one, the overlap
of word supports is accounted for by the overlap of shattered labels.
-/
set_option maxHeartbeats 800000

namespace SuffixUnion
open Finset AmpleBlock
open scoped Classical
noncomputable section

variable {X K J : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype J]

def Linear (e : J → K ↪ X) : Prop :=
  ∀ a b, a ≠ b → ∀ i j k l : K, e a i = e b k → e a j = e b l → i = j

def flip (c : W K) (i : K) : W K := fun k => if k = i then !(c k) else c k

def diff (c w : W K) : Finset K := univ.filter fun i => w i ≠ c i

def bits (S : Finset X) : W X := fun x => decide (x ∈ S)

def pad (b : K ↪ X) (c w : W K) : W X := bits ((diff c w).map b)

def spread (e : J → K ↪ X) (P : Finset (Finset K)) (a : Finset J) :
    Finset (Finset X) := a.biUnion fun j => P.image (Finset.map (e j))

def blocks (e : J → K ↪ X) (C : Finset (W K)) (c : W K) : Finset (W X) :=
  (spread e (C.image (diff c)) univ).image bits

variable {e : J → K ↪ X} {C : Finset (W K)} {c : W K}

private lemma undo (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

private lemma true_iff {x y : Bool} (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y <;> simp_all

private lemma flip_of_ne {x y : Bool} (h : x ≠ y) : (!x) = y := by
  cases x <;> cases y <;> simp_all

private lemma diff_iff {x y z : Bool} (h : x ≠ z ↔ y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

lemma bits_true (S : Finset X) (x : X) : bits S x = true ↔ x ∈ S := by
  simp [bits]

lemma pad_apply (b : K ↪ X) (c w : W K) (i : K) :
    pad b c w (b i) = xor (w i) (c i) := by
  apply true_iff
  rw [pad, bits_true, mem_map', diff, mem_filter]
  simp only [mem_univ, true_and]
  cases w i <;> cases c i <;> simp

lemma mem_blocks {v : W X} :
    v ∈ blocks e C c ↔ ∃ j, ∃ w ∈ C, pad (e j) c w = v := by
  constructor
  · intro hv
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hT
    exact ⟨j,w,hw,rfl⟩
  · rintro ⟨j,w,hw,rfl⟩
    exact mem_image.mpr ⟨(diff c w).map (e j),
      mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr
        ⟨diff c w,mem_image_of_mem _ hw,rfl⟩⟩,rfl⟩

lemma realize (e : J → K ↪ X) (c : W K) (j : J) (w : W K) (hw : w ∈ C) :
    ∃ v ∈ blocks e C c, ∀ i, xor (v (e j i)) (c i) = w i := by
  refine ⟨pad (e j) c w,mem_blocks.mpr ⟨j,w,hw,rfl⟩,fun i => ?_⟩
  rw [pad_apply,undo]

lemma project (he : Linear e) (hc : c ∈ C) (hf : ∀ i, flip c i ∈ C)
    (j : J) (v : W X) (hv : v ∈ blocks e C c) :
    (fun i => xor (v (e j i)) (c i)) ∈ C := by
  obtain ⟨a,w,hw,rfl⟩ := mem_blocks.mp hv
  by_cases eq : j = a
  · subst a
    simpa only [pad_apply,undo] using hw
  let u := pad (e a) c w
  have unique : ∀ i k, u (e j i) = true → u (e j k) = true → i = k := by
    intro i k hi hk
    obtain ⟨p,_,hp⟩ := mem_map.mp ((bits_true ((diff c w).map (e a)) (e j i)).mp hi)
    obtain ⟨q,_,hq⟩ := mem_map.mp ((bits_true ((diff c w).map (e a)) (e j k)).mp hk)
    exact he j a eq i k p q hp.symm hq.symm
  by_cases h : ∃ i, u (e j i) = true
  · obtain ⟨i,hi⟩ := h
    have ht : (fun k => xor (u (e j k)) (c k)) = flip c i := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip,hi]
      · have hz : u (e j k) = false := by
          cases hz : u (e j k) with
          | false => rfl
          | true => exact (hk (unique k i hz hi)).elim
        simp [flip,hk,hz]
    change (fun k => xor (u (e j k)) (c k)) ∈ C
    rw [ht]
    exact hf i
  · have ht : (fun k => xor (u (e j k)) (c k)) = c := by
      funext k
      have hz : u (e j k) = false := by
        cases hz : u (e j k) with
        | false => rfl
        | true => exact (h ⟨k,hz⟩).elim
      simp [hz]
    change (fun k => xor (u (e j k)) (c k)) ∈ C
    rw [ht]
    exact hc

lemma shat_map (e : J → K ↪ X) (c : W K) (j : J)
    {T : Finset K} (ht : concept_class_shatters C T) :
    concept_class_shatters (blocks e C c) (T.map (e j)) := by
  intro p
  let g : T ≃ T.map (e j) := Finset.equivMap (f := e j) (s := T)
  obtain ⟨w,hw,hp⟩ := ht (fun i => xor (p (g i)) (c i.val))
  refine ⟨pad (e j) c w,mem_blocks.mpr ⟨j,w,hw,rfl⟩,?_⟩
  intro x
  obtain ⟨i,rfl⟩ := g.surjective x
  change pad (e j) c w (e j i.val) = p (g i)
  rw [pad_apply,hp i,undo]

lemma shat_of_map (he : Linear e) (hc : c ∈ C) (hf : ∀ i, flip c i ∈ C)
    (j : J) {T : Finset K}
    (ht : concept_class_shatters (blocks e C c) (T.map (e j))) :
    concept_class_shatters C T := by
  intro p
  let g : T ≃ T.map (e j) := Finset.equivMap (f := e j) (s := T)
  obtain ⟨v,hv,hp⟩ := ht (fun x => xor (p (g.symm x)) (c (g.symm x).val))
  refine ⟨_,project he hc hf j v hv,?_⟩
  intro i
  have h : v (g i).val = xor (p (g.symm (g i))) (c (g.symm (g i)).val) := hp (g i)
  rw [g.symm_apply_apply] at h
  change v (e j i.val) = xor (p i) (c i.val) at h
  change xor (v (e j i.val)) (c i.val) = p i
  rw [h,undo]

lemma locate (he : Linear e) (hc : c ∈ C) (hf : ∀ i, flip c i ∈ C)
    {S : Finset X} (hs : concept_class_shatters (blocks e C c) S) :
    ∃ j, ∃ T : Finset K, concept_class_shatters C T ∧ T.map (e j) = S := by
  obtain ⟨v,hv,h⟩ := hs (fun _ => true)
  obtain ⟨j,w,_,rfl⟩ := mem_blocks.mp hv
  let T := univ.filter fun i => e j i ∈ S
  have heq : T.map (e j) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      have ht : x ∈ (diff c w).map (e j) :=
        (bits_true _ x).mp (h ⟨x,hx⟩)
      obtain ⟨i,_,hi⟩ := mem_map.mp ht
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ hx⟩,hi⟩
  refine ⟨j,T,shat_of_map he hc hf j ?_,heq⟩
  rwa [heq]

lemma bound (he : Linear e) (hc : c ∈ C) (hf : ∀ i, flip c i ∈ C)
    {d : ℕ} (bd : ∀ T, concept_class_shatters C T → T.card ≤ d) :
    ∀ S, concept_class_shatters (blocks e C c) S → S.card ≤ d := by
  intro S hs
  obtain ⟨j,T,ht,rfl⟩ := locate he hc hf hs
  simpa only [card_map] using bd T ht

lemma attain [Nonempty J] (e : J → K ↪ X) (c : W K) {d : ℕ}
    (hi : ∃ T, concept_class_shatters C T ∧ T.card = d) :
    ∃ S, concept_class_shatters (blocks e C c) S ∧ S.card = d := by
  obtain ⟨T,ht,heq⟩ := hi
  obtain ⟨j⟩ := ‹Nonempty J›
  exact ⟨T.map (e j),shat_map e c j ht,by rw [card_map,heq]⟩

private lemma small_lab (hc : c ∈ C) (hf : ∀ i, flip c i ∈ C)
    (S : Finset K) (hs : S.card ≤ 1) : S ∈ lab C := by
  apply mem_lab.mpr
  intro p
  by_cases h : ∃ i : S, c i.val ≠ p i
  · obtain ⟨i,hi⟩ := h
    refine ⟨flip c i.val,hf _,?_⟩
    intro j
    have eq : j = i := Subtype.ext (card_le_one.mp hs _ j.property _ i.property)
    subst j
    simpa [flip] using flip_of_ne hi
  · exact ⟨c,hc,fun i => Classical.byContradiction fun hne => h ⟨i,hne⟩⟩

private lemma spread_le (he : Linear e) (P Q : Finset (Finset K))
    (hcard : P.card ≤ Q.card) (hsmall : ∀ S : Finset K, S.card ≤ 1 → S ∈ P)
    (a : Finset J) : (spread e P a).card ≤ (spread e Q a).card := by
  classical
  induction a using Finset.induction_on with
  | empty => simp [spread]
  | @insert j a hj ih =>
    let add := fun R : Finset (Finset K) => R.image (Finset.map (e j))
    have hsub : add Q ∩ spread e Q a ⊆ add P ∩ spread e P a := by
      intro S hs
      obtain ⟨u,v⟩ := mem_inter.mp hs
      obtain ⟨T,_,hT⟩ := mem_image.mp u
      obtain ⟨k,hk,hk'⟩ := mem_biUnion.mp v
      obtain ⟨U,_,hU⟩ := mem_image.mp hk'
      have hlow : S.card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        have tx : x ∈ T.map (e j) := hT.symm ▸ hx
        have ty : y ∈ T.map (e j) := hT.symm ▸ hy
        have ux : x ∈ U.map (e k) := hU.symm ▸ hx
        have uy : y ∈ U.map (e k) := hU.symm ▸ hy
        obtain ⟨i,_,hi⟩ := mem_map.mp tx
        obtain ⟨l,_,hl⟩ := mem_map.mp ty
        obtain ⟨p,_,hp⟩ := mem_map.mp ux
        obtain ⟨q,_,hq⟩ := mem_map.mp uy
        have hil := he j k (fun eq => hj (eq.symm ▸ hk)) i l p q
          (hi.trans hp.symm) (hl.trans hq.symm)
        exact hi.symm.trans ((congrArg (e j) hil).trans hl)
      have ht : T.card ≤ 1 := by simpa only [← hT,card_map] using hlow
      have hu : U.card ≤ 1 := by simpa only [← hU,card_map] using hlow
      exact mem_inter.mpr ⟨mem_image.mpr ⟨T,hsmall T ht,hT⟩,
        mem_biUnion.mpr ⟨k,hk,mem_image.mpr ⟨U,hsmall U hu,hU⟩⟩⟩
    have hp : (add P).card = P.card := card_image_of_injective _ (Finset.map_injective _)
    have hq : (add Q).card = Q.card := card_image_of_injective _ (Finset.map_injective _)
    have h1 := card_union_add_card_inter (add P) (spread e P a)
    have h2 := card_union_add_card_inter (add Q) (spread e Q a)
    have h3 := card_le_card hsub
    simp only [spread,biUnion_insert]
    change (add P ∪ spread e P a).card ≤ (add Q ∪ spread e Q a).card
    omega

lemma ample [Nonempty J] (he : Linear e) (ha : is_ample_class C) (hc : c ∈ C)
    (hf : ∀ i, flip c i ∈ C) : is_ample_class (blocks e C c) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  apply ample_of_le ⟨pad (e j) c c,mem_blocks.mpr ⟨j,c,hc,rfl⟩⟩
  have sub : lab (blocks e C c) ⊆ spread e (lab C) univ := by
    intro S hs
    obtain ⟨k,T,ht,hT⟩ := locate he hc hf (mem_lab.mp hs)
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr ⟨T,mem_lab.mpr ht,hT⟩⟩
  have hd : Function.Injective (diff c) := by
    intro u v huv
    funext i
    have h : i ∈ diff c u ↔ i ∈ diff c v := by rw [huv]
    simp only [diff,mem_filter,mem_univ,true_and] at h
    exact diff_iff h
  have hb : Function.Injective (bits (X := X)) := by
    intro S T h
    ext x
    rw [← bits_true,← bits_true,h]
  have hcard : (lab C).card ≤ (C.image (diff c)).card := by
    rw [card_image_of_injective _ hd,lab_card ha]
  refine (card_le_card sub).trans ((spread_le he _ _ hcard (small_lab hc hf) univ).trans ?_)
  rw [blocks,card_image_of_injective _ hb]

end
end SuffixUnion
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

namespace SuffixMatrix
open Finset AmpleBlock AmpleTen
open scoped Classical
noncomputable section

abbrev Plane := ℕ → ℕ
def pack (v : Plane) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => pack v n t ||| (if (v t).testBit n then 2^t else 0)
lemma pack_bit (v : Plane) (n t j : ℕ) :
    (pack v n t).testBit j = true ↔ j < t ∧ (v j).testBit n = true := by
  induction t with
  | zero => simp [pack]
  | succ t ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true_iff,ih]
    by_cases e : j = t
    · subst j
      cases h : (v t).testBit n <;> simp [h]
    have lt : j < t+1 ↔ j < t := by omega
    split <;> simp [Nat.testBit_two_pow,Ne.symm e,lt]

def Xmask : ℕ := 2^2713 - 1
def differences (a : Plane) (n j : ℕ) :=
  if (a j).testBit n then Xmask ^^^ a j else a j
lemma changes {m n j : ℕ} {a : Plane} (hm : m < 2713) :
    (differences a n j).testBit m = true ↔ (a j).testBit n ≠ (a j).testBit m := by
  cases h : (a j).testBit n <;> cases g : (a j).testBit m <;>
    simp [differences,h,g,Xmask,Nat.testBit_xor,hm]

def sweep (a b : Plane) (n : ℕ) (sep : Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => sweep a b n sep j ||| (if sep then
      (differences b n j &&& (if (a j).testBit n then Xmask else a j))
    else differences a n j)

lemma diff_spec (a b : Plane) {m : ℕ} (hm : m < 2713) (n : ℕ) (sep : Bool) (t : ℕ)
    (h : (sweep a b n sep t).testBit m = true) :
    ∃ j < t, if sep then
       ((a j).testBit n = true ∨ (a j).testBit m = true) ∧ (b j).testBit n ≠ (b j).testBit m
     else (a j).testBit n ≠ (a j).testBit m := by
  induction t with
  | zero => simp [sweep] at h
  | succ j ih =>
    rw [sweep,Nat.testBit_or,Bool.or_eq_true_iff] at h
    rcases h with h|h
    · obtain ⟨k,hk,m⟩ := ih h
      exact ⟨k,by omega,m⟩
    refine ⟨j,by omega,?_⟩
    cases sep
    · exact (changes hm).mp h
    simp only [if_true,Nat.testBit_and,Bool.and_eq_true, changes hm] at h ⊢
    refine ⟨?_,h.1⟩
    by_cases e : (a j).testBit n = true
    · exact Or.inl e
    exact Or.inr (by simpa [e] using h.2)

structure Sheet where
  l₀ : Plane
  l₁ : Plane
  w₀ : Plane
  w₁ : Plane

def Sheet.msg (g : Sheet) (n : ℕ) := tile (pack g.l₀ n 10) (pack g.l₁ n 10)
def Sheet.out (g : Sheet) (n : ℕ) := bits (pack g.w₀ n 10) (pack g.w₁ n 10)
def marked (g : Sheet) (n : ℕ) (sep : Bool) :=
  (sweep g.l₀ g.w₀ n sep 10 ||| sweep g.l₁ g.w₁ n sep 10 ||| 2^n) &&& Xmask
def test (g : Sheet) (n : ℕ) :=
  let s := pack g.l₀ n 10
  let y := pack g.l₁ n 10
  (s < 1024 && y < 1024 && (cap y).H.testBit s) &&
  reach (pack g.w₀ n 10) (pack g.w₁ n 10) &&
  (marked g n false == Xmask) && (marked g n true == Xmask)

lemma result {g : Sheet} {n m : ℕ} (hm : m < 2713) (ne : n ≠ m) (sep : Bool)
    (h : marked g n sep = Xmask) :
    if sep then ∃ i ∈ g.msg n ∪ g.msg m, g.out n i ≠ g.out m i
    else g.msg n ≠ g.msg m := by
  have eq : (marked g n sep).testBit m = true := by rw [h]; simp [Xmask,hm]
  simp only [marked,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,
    Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq] at eq
  rcases eq.1.resolve_right ne with ha|ha
  · obtain ⟨j,hj,hw⟩ := diff_spec _ _ hm _ _ _ ha
    let i : I := ⟨j,hj⟩
    have em (t : ℕ) : Sum.inl i ∈ g.msg t ↔ (g.l₀ j).testBit t = true :=
      tilel.trans (mem_supp.trans ((pack_bit g.l₀ t 10 j).trans (and_iff_right hj)))
    have ew (t : ℕ) : g.out t (Sum.inl i) = true ↔ (g.w₀ j).testBit t = true :=
      (pack_bit g.w₀ t 10 j).trans (and_iff_right hj)
    cases sep
    · intro e
      have he := (em n).symm.trans ((show Sum.inl i ∈ g.msg n ↔ Sum.inl i ∈ g.msg m by rw [e]).trans (em m))
      exact hw (by simpa using he)
    change ((_ ∨ _) ∧ _) at hw
    exact ⟨Sum.inl i,mem_union.mpr (Or.imp (em n).mpr (em m).mpr hw.1),fun e =>
      hw.2 (by have he := ew n; rw [e,ew m] at he; simpa using he.symm)⟩
  · obtain ⟨j,hj,hw⟩ := diff_spec _ _ hm _ _ _ ha
    let i : I := ⟨j,hj⟩
    have em (t : ℕ) : Sum.inr i ∈ g.msg t ↔ (g.l₁ j).testBit t = true :=
      tiler.trans (mem_supp.trans ((pack_bit g.l₁ t 10 j).trans (and_iff_right hj)))
    have ew (t : ℕ) : g.out t (Sum.inr i) = true ↔ (g.w₁ j).testBit t = true :=
      (pack_bit g.w₁ t 10 j).trans (and_iff_right hj)
    cases sep
    · intro e
      have he := (em n).symm.trans ((show Sum.inr i ∈ g.msg n ↔ Sum.inr i ∈ g.msg m by rw [e]).trans (em m))
      exact hw (by simpa using he)
    change ((_ ∨ _) ∧ _) at hw
    exact ⟨Sum.inr i,mem_union.mpr (Or.imp (em n).mpr (em m).mpr hw.1),fun e =>
      hw.2 (by have he := ew n; rw [e,ew m] at he; simpa using he.symm)⟩

lemma contain {g u : Row} {idx : List ℕ} {v : ℕ → Limits}
    (hg : ∀ y, Valid (g y)) (hu : ∀ y, Valid (u y))
    (hv : ∀ y, Valid (v y).a ∧ Valid (v y).b)
    (ok : checkAll (list_ok g idx) = true) (ck : checkAll (checks g u idx v) = true)
    : lab (cls g) ⊆ (labels u).image (fun t => tile t.2 t.1) := by
  have each : ∀ S ∈ lab (cls g),
      S ∈ (labels u).image (fun t => tile t.2 t.1) ∧ S.card ≤ 4 := by
    intro S hs
    obtain ⟨s,bs,y,by',rfl⟩ := tile_surj S
    have h := byCheck ck by'
    simp only [checks,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true_iff,decide_eq_true_eq] at h
    have a := mem_bits (hv y).1.1 bs (project ok by' h.1.1.1 (mem_lab.mp hs))
    have b := mem_bits (hv y).2.1 bs (project ok by' h.1.1.2 (mem_lab.mp hs))
    have c := congrArg (fun n : ℕ => n.testBit s) h.1.2
    simp only [Nat.testBit_and,a,b,Bool.true_and] at c
    refine ⟨mem_image.mpr ⟨⟨y,s⟩,mem_sigma.mpr ⟨mem_range.mpr (by rw [extent]; exact by'),
      mem_filter.mpr ⟨mem_range.mpr bs,c⟩⟩,rfl⟩,?_⟩
    have bd := h.2.resolve_left (by intro z; simp [z] at c)
    rw [tile_card,wt y]
    exact (Nat.add_le_add ((hu y).2.2.2 s bs c) le_rfl).trans bd
  exact fun S hs => (each S hs).1
def mt0 : Plane
  | 0 => 0x80200810444b00401020889600810444b0208896008020080042008020010802001080042010102108960101021089601010210896004222581088960844b08962595c0202042112c0202042112c008444b021112c10896112c4b2b804040842258010889604222582112c225896570021112c08444b04225844b12cae0004108940008211280010422501020118100882148448a9680010422500020844a0204023020110429089152d00020844a0204023020110429089152d01020118100882148448a96810422582112c2258965b82112c2258965b844b12cb712cb72dde001001002008004004008020101020844b0040100402020410896008020101020844b004020204108960101020844b0040100402020410896008020101020844b004020204108960101020844b01020844b020844b04225844b12cb700004002002004010008008010040202041089600002
  | 1 => 0x100401020889500802041112a010208895041112a0100401000840100400210040021000840202042112a0202042112a0202042112a208444a821112a10895112a4aaac0404084225404040842254410889504222542112a225495558080810844a8821112a08444a84225444a92aab104222541088950844a8895255560008211280010422500020844a0204026820130421089112b80020844a000410894040804d0402608421122257000410894040804d04026084211222570204026820130421089112b820844a84225444a92aad84225444a92aad88952555b2555b56ee0020020040100080080100402020410895008020080404082112a01004020204108950080404082112a02020410895008020080404082112a01004020204108950080404082112a0202041089502041089504108950844a88952555b00008004004008020010010020080404082112a00004
  | 2 => 0x200802041012601004082024c020410126082024c0200802011080200804420080442011080404084224c0404084224c0404084224c0100093040024c21126224c934f40808108449808081084498020012608004984224c4499269e810102108930040024c10009308449889324d3d0080049820012610893112649a7a22104224c44208449888410893040854b042a5884b913a5cd8884108931108211260810a960854b10972274b9b1108211260810a960854b10972274b9b040854b042a5884b913a5cd841089308449889324d3688449889324d36912649a6d49a6d9b760040040080200100100200804040821126010040100808104224c02008040408211260100808104224c04040821126010040100808104224c02008040408211260100808104224c04040821126040821126082112610893112649a6d00010008008010040020020040100808104224c00008
  | 3 => 0x40100408212380200810424700408212381042470040100400210040100084010008400210080810844700808108447008081084470020891c08224704223844711c738101021088e0101021088e0041123810448e08447088e238e70202042111c0082247020891c1088e111c471ce010448e04112382111c22388e39c0020844700041088e00082111c081008c080461082222467100082111c00104223810201181008c21044448ce200104223810201181008c21044448ce2081008c0804610822224671082111c1088e111c471c71088e111c471c722388e38e8e38ee3ba008008010040020020040100808104223802008020101020844700401008081042238020101020844700808104223802008020101020844700401008081042238020101020844700808104223808104223810422382111c22388e38e00020010010020080040040080201010208447000010
  | 4 => 0x80200810423c00401020847800810423c0208478008020080042008020010802001080042010102108780101021087801010210878004111e01044780843c08781e07c020204210f0020204210f0008223c02088f01087810f03c0f8040408421e0010447804111e0210f021e0781f002088f008223c0421e043c0f03e0004108780008210f00010421e01020af010578210c43c787e0010421e00020843c020415e020af04218878f0fc0020843c020415e020af04218878f0fc1020af010578210c43c787e10421e0210f021e0781f8210f021e0781f843c0f03f0f03f0fc3c01001002008004004008020101020843c0040100402020410878008020101020843c004020204108780101020843c0040100402020410878008020101020843c004020204108780101020843c01020843c020843c0421e043c0f03f000040020020040100080080100402020410878000020
  | 5 => 0x10040100000000080200000000100000000000000010040102a83e10040aa0f840aa0faa83e2020400f8002020400f8002020400f8004821e00208780107c00f801ff8004040801f0004040801f0009043c00410f0020f801f003ff0008081003e0012087800821e0041f003e007fe002410f001043c0083e007c00ffc0044820f80089041f00112083e0020413002098041f07c07f80112083e00224107c0040826004130083e0f80ff00224107c0040826004130083e0f80ff0020413002098041f07c07f802083e0041f003e007fe0041f003e007fe007c00ffc00ffc00ffc00200200401000800801004020204107c00080200804040820f8001004020204107c000804040820f80020204107c00080200804040820f8001004020204107c000804040820f80020204107c00204107c004107c0083e007c00ffc0000080040040080200100100200804040820f80000040
  | 6 => 0x200802000000001004000000002000000000000000200802054fc02008153f008153f054fc0404081f0000404081f0000404081f0000903e00040f8001f8000fffe00000808103e0000808103e0001207c00081f0003f0001fffc00001010207c000240f800103e0007e0003fff80000481f000207c000fc0007fff000008903f00011207e0002240fc0004081c0040e007e007ff80002240fc0004481f8000810380081c00fc00fff00004481f8000810380081c00fc00fff00004081c0040e007e007ff800040fc0007e0003fff800007e0003fff800007fff00000fffff000004004008020010010020080404081f800010040100808103f000020080404081f8000100808103f0000404081f800010040100808103f000020080404081f8000100808103f0000404081f80004081f800081f8000fc0007fff000000010008008010040020020040100808103f000000080
  | 7 => 0x40100402083c00200804107800402083c004107800401004007000401001c001001c00070008080fe000008080fe000008080fe000011fc00007f00001fffff0000000010101fc000010101fc000023f80000fe00003ffffe0000000020203f8000047f00001fc00007ffffc000000008fe00003f80000fffff80000000111fc0000223f80000447f0000080fe0007f0007fff8000000447f0000088fe0000101fc000fe000ffff000000088fe0000101fc000fe000ffff000000080fe0007f0007fff80000007f000007ffffc000000007ffffc000000007ffffffff000000000080080100400200200401008080fe00000200802010101fc00000401008080fe000002010101fc000008080fe00000200802010101fc00000401008080fe000002010101fc000008080fe0000080fe00000fe00000fffff80000000000200100100200800400400802010101fc0000000100
  | 8 => 0x802008040fc0004010081f80008040fc00081f800080200801800080200600020060001800100ff000000100ff000000100ff0000001e0000007fffffe0000000000000201fe000000201fe0000003c000000ffffffc0000000000000403fc00000078000001ffffff80000000000000f0000003ffffff000000000000001e00000003c000000078000000ff000007ffff800000000000780000000f0000001fe00000fffff000000000000f0000001fe00000fffff00000000000ff000007ffff800000000007ffffff800000000000007fffffffffffff8000000000000000001001002008004004008020100ff00000004010040201fe00000008020100ff000000040201fe000000100ff00000004010040201fe00000008020100ff000000040201fe000000100ff0000000ff0000000fffffff00000000000000004002002004010008008010040201fe000000000200
  | 9 => 0x100401007f0000080200fe00001007f00000fe00001004010060001004018000401800060001ff000000001ff000000001ff000000001fffffff800000000000000000003fe000000003fe000000003fffffff000000000000000000007fc000000007ffffffe00000000000000000000fffffffc00000000000000000001e00000003c0000000780000000fffffff8000000000000000780000000f00000001fffffff0000000000000000f00000001fffffff0000000000000000fffffff80000000000000007ffffffffffffffffffff8000000000000000000000000000000020020040100080080100401ff00000000080200803fe00000000100401ff000000000803fe000000001ff00000000080200803fe00000000100401ff000000000803fe000000001ff000000000fffffffff0000000000000000000000080040040080200100100200803fe00000000000400
  | _ => 0
def mt1 : Plane
  | 0 => 0x1ff80000007fe00007fe00007fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffffffff00000000000000000000000000000000ffffffffe00000000000000000000000ffffffffe00000000000000000000000fffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000001001002007fe0000000000000000000000000000000000000000000000000000000000000000000000000000ffc00000000000007fe00000000000ffc00000000001fffffffffff0000000000000000000000000000000100000000000000200200400ffc0000000000000800
  | 1 => 0x7fe0000001ff80000007ffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffff800000000000000000000000000000007ffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000002002003ff80000000000000000000000000000000000000000000000000000000000000000000000000003ff00000000000001ff80000000000000fffffffffffffe0000000000000000000000000000000000000000002000000000000004004007ff0000000000000001000
  | 2 => 0x1ff8000000001fffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffc00000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004003ffc0000000000000000000000000000000000000000000000000000000000000000000000000000ffc0000000000000001ffffffffffffffff000000000000000000000000000000000000000000000000000000004000000000000008007ff8000000000000000002000
  | 3 => 0x1fffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000800000000000000fff8000000000000000000004000
  | 4 => 0x1ff8000000003ff0000001ff8000000ffffffe0000000000000000000000000000000000000000000000000000001ffffffffffe000000000000000000000000000000000000003ffffffffffc0000000000000000000000000007ffffffffff8000000000000000000000000000fffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400400801ff8000000000000000000000000000ffc00000000000007fe00000000000ffc00000000001fffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000800801003ff0000000000000000000000008000
  | 5 => 0x7fe000000000ffc000000001fffffffff000000000000000000000000000000000000000000000000001ffffffffffe000000000000000000000000000000000000003ffffffffffc000000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800800ffe0000000000000000000000000003ff00000000000001ff80000000000000fffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020001001001ffc000000000000000000000000010000
  | 6 => 0x1ff800000000000fffffffffffe0000000000000000000000000000000000000000000000001ffffffffffe00000000000000000000000000000000000000000000000003fffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000fff0000000000000000000000000000ffc0000000000000001ffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040002001ffe000000000000000000000000000020000
  | 7 => 0x1ffffffffffffff0000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000ffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080003ffe000000000000000000000000000000040000
  | 8 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffc000000000000000000000000000000000080000
  | 9 => 0x100000
  | _ => 0
def ot0 : Plane
  | 0 => 0x80200d14654b00401a28ca9600d14654ba28ca9600802008004200802001080200108004311112210a9711112210a9711112210a97fd310acf4c42b329476a2b6a59622222442152e2222442152ffa62159e988566528ed456d4b2c444448842a5ff4c42b3d310acca51da8ada9658fe988567a6215994a3b515b52cb0004410a94008821528011042a51022071910288008800021c0011042a500220854a20440e3220510011000043800220854a20440e322051001100004381022071910288008800021c6f3ca3fca51feaada965fca51feaada965ffdcb72cbff3cf73dde001001002008004004008031111220854b00401007cbca2e108fe00803e5e5170847f007cbca2e108ffe5e5170847f004010060203c75a99e008030101e3ad4cf0060203c75a99f0101e3ad4cf01020844b020844b04225844b12cb700004002002004010008008010040202041089600002
  | 1 => 0x1fa7e9fa2490211fd3f44920423fa24902114920423fa7e9fa7fd29fa7e9ff4a7e9ff4a7fd28e4e4c94a422e4e4c94a422e4e4c94a422008440a821102a00102102208a09c9c99294845c9c99294844010881504220540020420441141393932529088021102a08440a800408408822820042205410881500081081104505ff934a423ff2694847fe4d2908e6c9f94e4fc24c6059931447fe4d2908ffc9a5211cd93f29c9f8498c0b326288ffc9a5211cd93f29c9f8498c0b326288e6c9f94e4fc24c6059931441dc60c984264c44a92aad84264c44a92aada49d275dbdefbfeff7ff4ff4fe9fa7fd3fd3fa7e8e4e4c9a5211fd3f4fd22021f54a267fa7e91010faa5133fd22021f54a2671010faa5133fd3f4fd1e9e810006e7fa7e8f4f40800373fd1e9e810006e6f4f40800373e40c108950c108958844ad195655cbfffd3fe9fe9fd3f4ffa7fa7f4fd200000200081ffffb
  | 2 => 0x1b5ed7b5db6c100daf6bb6d8201b5db6c100b6d8201b5ed7b5f9ad7b5ed7e6b5ed7e6b5f9ad77b7b08b5a017b7b08b5a017b7b08b5a01f83ff6ce0ffdb221120020080002f6f6116b402f6f6116b403f07fed9c1ffb6442240040100005edec22d6807e0ffdb383ff6c88448008020000fc1ffb6707fed910890010040000cc12b5a0198256b403304ad680040804004020484051020003304ad68066095ad000810080080409080a20400066095ad000810080080409080a204000040804004020484051020006e1089b0844d889324d368844d889324d36adbf6fff79baedbb63f6bf6bed7b5fdafdafb5ed77b7b095ad00daf6bdaff7f61eb5fb3b5ed7fbfb0f5afd9daff7f61eb5fb3fbfb0f5afd9daf6bdacd6d67cb5fa3b5ed66b6b3e5afd1dacd6d67cb5fa26b6b3e5afd1000821122082112290899412248a94ffdafed7ed7daf6bfb5fb5f6bdae04040a211a3ffff7
  | 3 => 0x1fb7edfb269880cfdbf64d31019fb269880c4d31019fb7edfb7fdadfb7edff6b7edff6b7fdace6e6cd6b018e6e6cd6b018e6e6cd6b018028cc568a3315a94987511a46185cdcd9ad6031cdcd9ad603005198ad14662b52930ea2348c30b9b9b35ac0600a3315a28cc56a5261d44691861014662b45198ad4a4c3a88d230c3ff9b6b01bff36d6037fe6dac06eecdf0266f815ce17bb77317fe6dac06ffcdb580ddd9be04cdf02b9c2f76ee62ffcdb580ddd9be04cdf02b9c2f76ee62eecdf0266f815ce17bb773115ce5c794ae3d556d59e394ae3d556d59e3862c8b2c512386e199ff6ff6fedfb7fdbfdbfb7ece6e6cdb580cfdbf6fd82425dd6b31ffb7ec1212eeb598ffd82425dd6b31e1212eeb598ffdbf6fd9edec1821211fb7ecf6f60c10908fd9edec1821210f6f60c10908e61c52a0c1c52a0ca9546da0c83041fffdbfedfedfdbf6ffb7fb7f6fda0c0c1a6338ffffef
  | 4 => 0x1f7fdff7afbdc3efbfef5f7b87df7afbdc3e5f7b87df7fdff7ffbdff7fdffef7fdffef7ffbdeefefdef787cefefdef787cefefdef787c06eee131bbb84c10ac0204c137c1dfdfbdef0f9dfdfbdef0f80dddc26377709821580409826f83bfbf7bde1f01bbb84c6eee13042b0081304df003777098dddc2608560102609be1ffbef787fff7def0fffefbde1fefde50fef287fde3c038581ffefbde1fffdf7bc3fdfbca1fde50ffbc78070b03ffdf7bc3fdfbca1fde50ffbc78070b03efde50fef287fde3c038581800002035ad028330cc5835ad028330cc583e7f9fcb0f1099265dfeffeffdff7ffbffbff7fdeefefdf7bc3efbfeffbcdedf92f7801f7fde6f6fc97bc00fbcdedf92f78006f6fc97bc00fbfeffbfdfde3cf787ff7fdfefef1e7bc3ffbfdfde3cf787fefef1e7bc3fee24f787424f7874dac3a00761d8b8fffbffdffdffbfefff7ff7feffbe1c1c3ae7069fffdf
  | 5 => 0x2b83e00000ae0f800ae0fab83e2020480f8002020480f8002020480f801b030f6cc0c3db3201bffa32004fc4040901f0004040901f0036061ed98187b664037ff464009f88081203e006c0c3db3030f6cc806ffe8c8013fd8187b66061ed9900dffd190027e44920f80089241f00112483e00a4090000480041b07c05f80112483e00224907c014812000090008360f80bf00224907c014812000090008360f80bf00a4090000480041b07c05f805fbf69fc93effe8c9b337c93effe8c9b337fd80103fffdc460027c00c008000070030020000020204907c00000000036160fe0fffe00001b0b07f07fff0036160fe0ffffb0b07f07fff000000016968920fa0000000b4b44907d000016968920fa00b4b44907d008459007265900726803dffc08003ffff00380180100000e006004000023c3c78007fffffbf
  | 6 => 0x10040100000000080200000000100000000000000010040107f7fe10041fdff841fdffff7fe6060c9ff8006060c9ff8006060c9ff801200ef6c803bdb206dbf0001734f4c0c193ff000c0c193ff002401ded90077b640db7e0002e69e9818327fe004803bdb200ef6c81b6fc0005cd3d90077b6401ded9036df8000b9a7acd91ff8019b23ff0033647fe00e4483002418037f002ffd8033647fe0066c8ffc01c890600483006fe005ffb0066c8ffc01c890600483006fe005ffb00e4483002418037f002ffd801f6e09b27befc26cdcd36a7befc26cdcd3680409ffff02000ee67c20c20840107083082100406060c8ffc0008020083e1e1fdffffe10041f0f0fefffff083e1e1fdffffff0f0fefffff08020081e9e991ffa0010040f4f4c8ffd00081e9e991ffa00f4f4c8ffd00a4d80fb26d80fb2607fdf8000fdfffff08384184108020e106104200827c7cf80fffffff7f
  | 7 => 0x1b7edfb7df7e126dbf6fbefc24db7df7e126befc24db7edfb7f8bdfb7edfe2f7edfe2f7f8bdf7f7f20f7a4d7f7f20f7a4d7f7f20f7a4ce03ffff80ffffe84000a6cdb34f6fefe41ef49afefe41ef499c07ffff01ffffd080014d9b669edfdfc83de93380ffffe03ffffa100029b36cd3d701ffffc07ffff420005366d9a7aee42f7a4ddc85ef49bb90bde93842054b102a5c00f8078d803b90bde9377217bd270840a962054b801f00f1b0077217bd270840a962054b801f00f1b00842054b102a5c00f8078d807b000814213668b32cd32c213668b32cd32fd9b66d0a000000001f6ff6fedfb7fdbfdbfb7edf7f7f217bd26dbf6fdbefefe42f7fffb7edf7f7f217bfffdbefefe42f7fff7f7f217bfffdbf6fdbcdede41ff801b7ede6f6f20ffc00dbcdede41ff8006f6f20ffc000402f7b2602f7b26000000264992f5ffdbfedfedfdbf6ffb7fb7f6fdbefcfc03fffffffeff
  | 8 => 0x300c03040fc0001806081f80003040fc00081f8000300c03000800300c002000c0020000801009f0000001009f0000001009f0000001e0000007f4424c00000000000002013e0000002013e0000003c000000fe8849800000000000004027c00000078000001fd109300000000000000f0000003fa21260000000000000012020000024040000048080000ef09ab4e0f80484bd10204f848080000090100001de13569c1f009097a20409f090100001de13569c1f009097a20409fef09ab4e0f80484bd10204ffbfffb3000408008032cd108000100400007dff7fff7fffffffffc60c608c0307183182300c1009f010000018060182013e02b5db2300c1009f015aed9182013e02b5db3009f015aed918060182213e7c007ee300c1109f3e003f7182213e7c007ef109f3e003f7ff08000990000000deffffdff7ffffff1838c18c118060e306304601800001fffffffffdff
  | 9 => 0xb02c0b03ffc000581607ff8000b03ffc0007ff8000b02c0b018800b02c062002c06200188009fff00000009fff00000009fff00000001fd10937fffffe000000000000013ffe00000013ffe00000003fa2126ffffffc000000000000027ffc00000007f4424dffffff800000000000000fe8849bffffff000000000000013e02000027c0400004f808000010c1f007b2a5c84bd10204dcf80800009f01000002183e00f654b9097a20409b9f01000002183e00f654b9097a20409b10c1f007b2a5c84bd10204d840004c908000100400007ffbf7ff7fcd32fdff7fff7fffffffffd60d60ac0b07583582b02c09fff0100000581605813ffe02b5db2b02c09fff015aed95813ffe02b5db29fff015aed9581605813fde7c007eeb02c09fef3e003f75813fde7c007ee9fef3e003f7000000000f7fff66deffffdff7ffffff583ac1ac158160eb06b056058001fffffffffffbff
  | _ => 0
def ot1 : Plane
  | 0 => 0x1fffffffffffffffffffffffffffffffffffffffffe000000000001ff800000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000ffffffffffffffffffffffffffffffff000000001fffffffffffffffffffffff000000001fffffffffffffffffffffff000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ffeffdff8019f9f36003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000003fffffffffffff801fffffffffff003ffffffffffe00000000000fffffffffffffffffffffffffffffffeffffffffffffff1ffdffbff003fffffffffffff7ff
  | 1 => 0x1fffffffffffffffffffffffffffffffffffffffffe00001ff80000000000000001ffff80001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000007fffffffffffffffffffffffffffffff800000000000000001fffffffffffffffffffffff00000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9ffcffc007ff9f9f36003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000fffffffffffffe00001fffffffffff00000000000001ffffffffffffffffffffffffffffffffffffffffffdffffffffffffff3ff9ff800fffffffffffffffefff
  | 2 => 0x1ff8000000001fffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffc0000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000001fffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000004003ffc0000000000000000000000000000000000000000000000000000000000000000000000000000ffc0000000000000000007fffffffffffff003ffffffffffe0000000000000000000000000000000000000000004000000000000008007ffbff0000000000000002000
  | 3 => 0x1fffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffff800000000fffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000007ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000fffff003ffffffffffe000000000000000000000000000001fffffffffff0000000000000000000000000000000800000000000000fff800000ffc0000000000004000
  | 4 => 0xffc000000000000000000fffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffc00000000003fffffffffffffffffffffffffff800000000007fffffffffffffffffffffffffff0000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe3ffbff7fe007ffffffffffe6060c9ffc0000000003fffffffffffff801fffffffffff003ffffffffffe00000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffc7ff7feffc00ffffffffffffffffffffffff7fff
  | 5 => 0x1ff8000000000000000000007ffffff0000001ffffffffffffffffffffffffffffffffe0000000000000000000001ffffffffffffffffffffffffffffffffffffffc0000000000000000000003fffffffffffffffffffffffffff800000000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7ff3ff001fffffffffffffe6060c9ffc0000000fffffffffffffe00001fffffffffff00000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffcffe7fe003fffffffffffffffffffffffffeffff
  | 6 => 0x1ff800000000000fffffffffffe0000000000000000000000000000000000000000000000001ffffffffffe0000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffff800000000007fffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000fff0000000000000000000000000000ffc0000000000000000007fffffffffffff003ffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040002001ffeffc000000000000000000000000020000
  | 7 => 0x1ffffffffffffff0000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffe00000000001fffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff0000000000000000000000000000000fffff003ffffffffffe000000000000000000000000000001fffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080003ffe000003ff0000000000000000000000040000
  | 8 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffc000000000000000000000000000000000080000
  | 9 => 0x100000
  | _ => 0

def table : Sheet := ⟨mt0,mt1,ot0,ot1⟩
def chunk (j : ℕ) := (List.range 256).all fun i => decide (j*256+i ≥ 2713) || test table (j*256+i)
lemma ch0 : chunk 0 = true := by decide +kernel
lemma ch1 : chunk 1 = true := by decide +kernel
lemma ch2 : chunk 2 = true := by decide +kernel
lemma ch3 : chunk 3 = true := by decide +kernel
lemma ch4 : chunk 4 = true := by decide +kernel
lemma ch5 : chunk 5 = true := by decide +kernel
lemma ch6 : chunk 6 = true := by decide +kernel
lemma ch7 : chunk 7 = true := by decide +kernel
lemma ch8 : chunk 8 = true := by decide +kernel
lemma ch9 : chunk 9 = true := by decide +kernel
lemma ch10 : chunk 10 = true := by decide +kernel

lemma allgood (n : ℕ) (h : n < 2713) : test table n = true := by
  have ok : ∀ j < 11, chunk j = true := by
    intro j hj
    interval_cases j
    · exact ch0
    · exact ch1
    · exact ch2
    · exact ch3
    · exact ch4
    · exact ch5
    · exact ch6
    · exact ch7
    · exact ch8
    · exact ch9
    · exact ch10

  have a := List.all_eq_true.mp (ok (n/256) (by omega)) (n%256)
    (List.mem_range.mpr (by omega))
  rw [show n/256*256+n%256 = n by omega] at a
  simpa [Nat.not_le.mpr h] using a

abbrev N := Fin 2713
def tag (i : N) := table.msg i
def valword (i : N) := table.out i
lemma facts (n : N) :
    tag n ∈ (labels cap).image (fun t => tile t.2 t.1) ∧ valword n ∈ exampleC ∧
    marked table n false = Xmask ∧ marked table n true = Xmask := by
  have a := allgood n n.isLt
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨s,y⟩,h⟩,m⟩,z⟩,q⟩ := a
  refine ⟨?_,reaches m,z,q⟩
  refine mem_image.mpr ⟨⟨pack table.l₁ n 10,pack table.l₀ n 10⟩,?_,rfl⟩
  exact mem_sigma.mpr ⟨mem_range.mpr (by rw [extent]; exact y),
    mem_filter.mpr ⟨mem_range.mpr s,h⟩⟩

lemma tag_inj : Function.Injective tag := by
  intro i j h
  by_contra ne
  have ab : table.msg i ≠ table.msg j :=
    result j.isLt (fun e => ne (Fin.ext e)) false (facts i).2.2.1
  exact ab h

lemma separate {n m : N} (ne : n ≠ m) :
    ∃ i ∈ tag n ∪ tag m, valword n i ≠ valword m i :=
  result m.isLt (fun e => ne (Fin.ext e)) true (facts n).2.2.2

lemma filled : lab exampleC ⊆ univ.image tag := by
  have sub : lab exampleC ⊆ (labels cap).image (fun t => tile t.2 t.1) :=
    contain (g := actual) (u := cap) (v := boundAt) (idx := ids)
      (fun _ => cat_ok _) (fun _ => cat_ok _) (fun _ => ⟨cat_ok _,cat_ok _⟩)
      listCheck matrixCheck
  have eq : univ.image tag = (labels cap).image (fun t => tile t.2 t.1) := by
    apply eq_of_subset_of_card_le
    · intro S hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact (facts i).1
    apply card_image_le.trans
    rw [card_image_of_injective _ tag_inj,card_univ,(cards (g := cap) (fun _ => cat_ok _)).2]
    exact le_of_eq (by rw [Fintype.card_fin]; decide +kernel)
  exact eq.symm ▸ sub

lemma center_table : tag 0 = ∅ ∧ valword 0 = center := by decide +kernel

def ix : K → N
  | .inl i => ⟨i.val+1,by have := i.isLt; unfold I at *; omega⟩
  | .inr i => ⟨i.val+11,by have := i.isLt; unfold I at *; omega⟩
lemma single_table : ∀ j : K, tag (ix j) = {j} ∧ valword (ix j) = SuffixUnion.flip center j := by
  decide +kernel

lemma low (n : N) (i : K) (out : i ∉ tag n) (size : (tag n).card ≤ 1) :
    valword n i = center i := by
  by_cases ne : (tag n).Nonempty
  · obtain ⟨j,hj⟩ := ne
    have eq : tag n = {j} := by
      ext a
      rw [mem_singleton]
      exact ⟨fun h => card_le_one.mp size _ h _ hj,fun h => h.symm ▸ hj⟩
    have e : n = ix j := tag_inj (eq.trans (single_table j).1.symm)
    have h : i ≠ j := fun v => out (v.symm ▸ hj)
    rw [e,(single_table j).2,SuffixUnion.flip,if_neg h]
  have e : n = 0 := tag_inj ((not_nonempty_iff_eq_empty.mp ne).trans center_table.1.symm)
  rw [e,center_table.2]

lemma neighbor (i : K) : SuffixUnion.flip center i ∈ exampleC :=
  (single_table i).2 ▸ (facts (ix i)).2.1

lemma high : ∃ S, concept_class_shatters exampleC S ∧ S.card = 4 := by
  refine ⟨tile 15 0,?_,by decide +kernel⟩
  have h : ∀ t ∈ lab (family big), t.map l ∈ lab exampleC := by
    intro t ht
    apply mem_lab.mpr
    intro p
    let e : t ≃ t.map l := Finset.equivMap (f := l) (s := t)
    obtain ⟨w,hw,eq⟩ := mem_lab.mp ht (fun i => p (e i))
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    have nv : bits n 51 ∈ exampleC := by
      refine (mem_cls (g := actual) (w := bits n 51)).mpr ⟨51,by decide,n,?_,rfl⟩
      rw [show (actual 51).C = big by decide +kernel]
      exact hn
    refine ⟨_,nv,?_⟩
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact eq i
  rw [show tile 15 0 = (supp 15).map l by decide +kernel]
  apply mem_lab.mp
  apply h
  rw [big_labels]
  exact mem_image.mpr ⟨15,mem_filter.mpr ⟨mem_range.mpr (by decide),by decide +kernel⟩,rfl⟩

end
end SuffixMatrix
set_option Elab.async false

namespace SuffixMatrix
open Finset AmpleBlock AmpleTen
open scoped Classical
noncomputable section

lemma decode (w : W K) (hw : w ∈ exampleC) (Y : Finset K) :
    ∃ n, tag n ⊆ Y ∧ (tag n).card ≤ 4 ∧ matchAt Y (valword n) w := by
  let A : Finset N := univ.filter fun n => tag n ⊆ Y ∧ (tag n).card ≤ 4
  let π : W K → Y → Bool := fun v i => v i.val
  have inj : Set.InjOn (π ∘ valword) (↑A : Set N) := by
    intro n hn m hm e
    by_contra ne
    obtain ⟨i,hi,he⟩ := separate ne
    exact he (congrFun e ⟨i,union_subset (mem_filter.mp hn).2.1 (mem_filter.mp hm).2.1 hi⟩)
  have sub : (lab exampleC).filter (· ⊆ Y) ⊆ A.image tag := by
    intro S hs
    obtain ⟨sm,sy⟩ := mem_filter.mp hs
    obtain ⟨n,_,rfl⟩ := mem_image.mp (filled sm)
    exact mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,sy,valid_example.2 _ (mem_lab.mp sm)⟩,rfl⟩
  have eq : A.image (π ∘ valword) = exampleC.image π := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨n,_,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ (facts n).2.1
    rw [card_image_of_injOn inj]
    exact (pajor_proj exampleC Y).trans ((card_le_card sub).trans card_image_le)
  obtain ⟨n,hn,e⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem π hw :
    π w ∈ A.image (π ∘ valword))
  exact ⟨n,(mem_filter.mp hn).2.1,(mem_filter.mp hn).2.2,fun i hi => congrFun e ⟨i,hi⟩⟩

end
end SuffixMatrix

namespace SuffixProper
open SuffixMatrix SuffixUnion Finset AmpleBlock
open scoped Classical
noncomputable section
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [Nonempty J]
    {e : J → K ↪ X}

def value (e : J → K ↪ X) (j : J) (n : N) :=
  pad (e j) SuffixMatrix.center (valword n)
lemma little (e : J → K ↪ X) (j : J) (n : N) (size : (tag n).card ≤ 1) :
    value e j n = SuffixUnion.bits ((tag n).map (e j)) := by
  suffices he : diff SuffixMatrix.center (valword n) = tag n by
    unfold value pad
    rw [he]
  have e' : ∀ i ∈ tag n, valword n i ≠ SuffixMatrix.center i := by
    intro i h
    have en : tag n = {i} := by
      ext k
      rw [mem_singleton]
      exact ⟨fun m => card_le_one.mp size _ m _ h,fun m => m.symm ▸ h⟩
    have eq : n = ix i := tag_inj (en.trans (single_table i).1.symm)
    rw [eq,(single_table i).2,SuffixUnion.flip,if_pos rfl]
    simp
  ext i
  simp only [diff,mem_filter,mem_univ,true_and]
  exact ⟨fun a => Classical.byContradiction fun h => a (low n i h size),e' i⟩

lemma equal (he : Linear e) (j k : J) (n m : N)
    (h : (tag n).map (e j) = (tag m).map (e k)) :
    value e j n = value e k m := by
  by_cases same : j = k
  · subst k
    have nm := tag_inj (Finset.map_injective (e j) h)
    rw [nm]
  have size : (tag n).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,_,hi⟩ := mem_map.mp (h ▸ mem_map_of_mem (e j) ha : e j a ∈ (tag m).map (e k))
    obtain ⟨l,_,hl⟩ := mem_map.mp (h ▸ mem_map_of_mem (e j) hb : e j b ∈ (tag m).map (e k))
    exact he j k same a b i l hi.symm hl.symm
  have sm : (tag m).card ≤ 1 := by
    rw [← card_map (f := e k),← h,card_map]
    exact size
  rw [little e j n size,little e k m sm,h]

lemma proper (he : Linear e) :
    ∃ f : Finset X → W X, (∀ S, f S ∈ blocks e exampleC SuffixMatrix.center) ∧
    ∀ v ∈ blocks e exampleC SuffixMatrix.center, ∀ Y : Finset X,
      ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ 4 ∧ matchAt Y (f S) v := by
  have each (S : Finset X) :
      ∃ w ∈ blocks e exampleC SuffixMatrix.center, ∀ j n,
        (tag n).map (e j) = S → w = value e j n := by
    by_cases h : ∃ j n, (tag n).map (e j) = S
    · obtain ⟨j,n,rfl⟩ := h
      exact ⟨value e j n,mem_blocks.mpr ⟨j,_,(facts n).2.1,rfl⟩,
        fun k m eq => equal he j k n m eq.symm⟩
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨value e j 0,mem_blocks.mpr ⟨j,_,(facts 0).2.1,rfl⟩,
      fun a b eq => (h ⟨a,b,eq⟩).elim⟩
  choose f mem eq using each
  refine ⟨f,mem,?_⟩
  intro v hv Y
  obtain ⟨j,w,hw,rfl⟩ := mem_blocks.mp hv
  let Q := univ.filter (fun i => e j i ∈ Y)
  obtain ⟨n,nq,size,hit⟩ := decode w hw Q
  refine ⟨(tag n).map (e j),?_,by simpa using size,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp (nq hi)).2
  rw [eq _ j n rfl]
  intro x hx
  by_cases a : ∃ i, e j i = x
  · obtain ⟨i,rfl⟩ := a
    rw [value,pad_apply,pad_apply,hit _ (mem_filter.mpr ⟨mem_univ _,hx⟩)]
  have no (u : W K) : x ∉ (diff SuffixMatrix.center u).map (e j) := by
    intro h
    obtain ⟨i,_,e⟩ := mem_map.mp h
    exact a ⟨i,e⟩
  simp [value,pad,SuffixUnion.bits,no]

end
end SuffixProper

theorem ample_suffix_block_compression {X J : Type} [Fintype X] [DecidableEq X]
    [Fintype J] [Nonempty J] {e : J → SuffixMatrix.K ↪ X} (he : SuffixUnion.Linear e) :
    ∃ f : Finset X → X → Bool,
      (∀ S, f S ∈ SuffixUnion.blocks e SuffixMatrix.exampleC SuffixMatrix.center) ∧
      ∀ v ∈ SuffixUnion.blocks e SuffixMatrix.exampleC SuffixMatrix.center, ∀ Y : Finset X,
        ∃ S : Finset X, S ⊆ Y ∧ S.card ≤ 4 ∧ ∀ i ∈ Y, f S i = v i := by
  exact SuffixProper.proper he
