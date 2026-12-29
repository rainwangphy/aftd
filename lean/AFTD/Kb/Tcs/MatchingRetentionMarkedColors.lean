import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.Tcs.MatchingRetentionSignatureSum

/-!
# matching_retention_marked_colors

Topic: combinatorics   Node: cc3717867073

Provenance: helper lemma. IN-3305, OP-4566. Cut count for matching_retention_fractional_coloring using matching_retention_label_count and the whole-block splitting method of OP-87. Experiment 89815.

Assign palettes to edges so disjoint edges have disjoint palettes. Assume all edges nonempty and no p+1 pack in W. Fix a set S of colors. For each X in a family T of subsets of W choose a packing M(X) of p edges in X whose palettes together cover S. If h of its edges have a color in S, give X score 2^h times (p−h+1). The sum of the scores is at most 2^|W|.
-/

namespace Retain.Palette
open Finset Retain.Cuts
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {H M : Finset (Finset V)} {W X : Finset V} {p b : ℕ}
  {c : Finset V → Finset C} {S Q : Finset C}

def valid (H : Finset (Finset V)) (c : Finset V → Finset C) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, Disjoint e f → Disjoint (c e) (c f)

def active (c : Finset V → Finset C) (S : Finset C) (M : Finset (Finset V)) :=
  M.filter fun e => ¬ Disjoint S (c e)

def score (c : Finset V → Finset C) (S : Finset C) (M : Finset (Finset V)) : ℕ :=
  2 ^ (active c S M).card * ((M \ active c S M).card + 1)

def labels (c : Finset V → Finset C) (S : Finset C) (M : Finset (Finset V)) :=
  M.powerset.image fun A => (A.card, S ∩ A.biUnion c)

omit [DecidableEq C] in
lemma separate (hc : valid H c) (f : fits H X M)
    {e a : Finset V} (he : e ∈ M) (ha : a ∈ M)
    {i : C} (ue : i ∈ c e) (ua : i ∈ c a) : e = a := by
  by_contra h
  exact disjoint_left.mp (hc e (f.1 e he).1 a (f.1 a ha).1 (f.2 e he a ha h)) ue ua

lemma score_le (hc : valid H c) (f : fits H X M) (S : Finset C) :
    score c S M ≤ (labels c S M).card := by
  let D := active c S M
  let E := M \ D
  let read := fun L : ℕ × Finset C =>
    let A := D.filter fun e => ¬ Disjoint L.2 (c e)
    (A, L.1 - A.card)
  have sub : D ⊆ M := filter_subset _ _
  have r : D.powerset ×ˢ range (E.card + 1) ⊆ (labels c S M).image read := by
    rintro ⟨A,j⟩ h
    obtain ⟨ha,hj⟩ := mem_product.mp h
    have ad := mem_powerset.mp ha
    obtain ⟨B,be,bj⟩ := exists_subset_card_eq (Nat.le_of_lt_succ (mem_range.mp hj))
    have dm : A ∪ B ⊆ M := union_subset (ad.trans sub) (be.trans sdiff_subset)
    have ab : Disjoint A B := Disjoint.mono ad be disjoint_sdiff_self_right
    refine mem_image.mpr ⟨((A ∪ B).card, S ∩ (A ∪ B).biUnion c),
      mem_image.mpr ⟨A ∪ B,mem_powerset.mpr dm,rfl⟩,?_⟩
    have d : D.filter (fun e => ¬ Disjoint (S ∩ (A ∪ B).biUnion c) (c e)) = A := by
      ext e
      rw [mem_filter]
      constructor
      · rintro ⟨hd,hn⟩
        obtain ⟨i,hi,he⟩ := not_disjoint_iff.mp hn
        obtain ⟨a,ha,hia⟩ := mem_biUnion.mp (mem_inter.mp hi).2
        have eq := separate hc f (sub hd) (dm ha) he hia
        subst a
        exact (mem_union.mp ha).resolve_right fun h' => (mem_sdiff.mp (be h')).2 hd
      · intro ha
        have de := ad ha
        obtain ⟨i,hi,he⟩ := not_disjoint_iff.mp (mem_filter.mp de).2
        exact ⟨de,not_disjoint_iff.mpr ⟨i,mem_inter.mpr
          ⟨hi,mem_biUnion.mpr ⟨e,mem_union_left _ ha,he⟩⟩,he⟩⟩
    simp only [read,d,card_union_of_disjoint ab,bj,Nat.add_sub_cancel_left]
  have l := (card_le_card r).trans card_image_le
  rw [card_product,card_powerset,card_range] at l
  exact l

def readCut (H : Finset (Finset V)) (c : Finset V → Finset C) (S : Finset C)
    (Y : Finset V) :=
  (hypergraph_matching_number (H.filter fun a => a ⊆ Y),
   S ∩ (H.filter fun a => a ⊆ Y).biUnion c)

lemma record (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hc : valid H c) (x : X ⊆ W) (f : fits H X M)
    (d : M.card = p) (cov : S ⊆ M.biUnion c)
    (L : ℕ × Finset C) (l : L ∈ labels c S M) :
    ∃ U ⊆ X, ∀ Y ⊆ W, Y ∩ X = U → Y ∈ W.powerset ∧ readCut H c S Y = L := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp l
  have am := mem_powerset.mp ha
  refine ⟨A.biUnion id,biUnion_subset.mpr (fun e he => (f.1 e (am he)).2),?_⟩
  intro Y y eq
  have first : ∀ e ∈ A, e ⊆ Y := by
    intro e he v hv
    have h : v ∈ A.biUnion id := mem_biUnion.mpr ⟨e,he,hv⟩
    rw [← eq] at h
    exact (mem_inter.mp h).1
  have rest : ∀ e ∈ M \ A, e ⊆ W \ Y := by
    intro e he v hv
    obtain ⟨em,ea⟩ := mem_sdiff.mp he
    have vx := (f.1 e em).2 hv
    refine mem_sdiff.mpr ⟨x vx,?_⟩
    intro vy
    obtain ⟨a,h,va⟩ := mem_biUnion.mp (eq ▸ mem_inter.mpr ⟨vy,vx⟩ : v ∈ A.biUnion id)
    exact disjoint_left.mp (f.2 e em a (am h) (by rintro rfl; contradiction)) hv va
  refine ⟨mem_powerset.mpr y, Prod.ext ?_ ?_⟩
  · have atY := size (part f am first)
    have out := size (part f sdiff_subset rest)
    apply le_antisymm _ atY
    by_contra! big
    have too := join_pack hne (show Pack H Y (A.card + 1) from big) out
      disjoint_sdiff_self_right
    have ct : A.card + 1 + (M \ A).card = p+1 := by
      have := card_sdiff_add_card_eq_card am
      omega
    rw [ct] at too
    exact hp (grow too (union_subset y sdiff_subset))
  · change S ∩ (H.filter fun a => a ⊆ Y).biUnion c = S ∩ A.biUnion c
    ext i
    simp only [mem_inter,mem_biUnion,mem_filter]
    refine and_congr_right fun hi => ⟨?_,?_⟩
    · rintro ⟨e,⟨eh,ey⟩,ie⟩
      obtain ⟨a,h,ia⟩ := mem_biUnion.mp (cov hi)
      refine ⟨a,?_,ia⟩
      by_contra no
      have da : Disjoint e a := Disjoint.mono ey (rest a (mem_sdiff.mpr ⟨h,no⟩))
        disjoint_sdiff_self_right
      exact disjoint_left.mp (hc e eh a (f.1 a h).1 da) ie ia
    · rintro ⟨e,he,ie⟩
      exact ⟨e,⟨(f.1 e (am he)).1, first e he⟩,ie⟩

end Retain.Palette

open Finset Retain Retain.Cuts Retain.Palette in
theorem matching_retention_marked_colors {V C : Type} [DecidableEq V] [DecidableEq C]
    (H : Finset (Finset V)) (W : Finset V) (p : ℕ) (c : Finset V → Finset C)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hc : valid H c) (S : Finset C)
    (T : Finset (Finset V)) (ht : T ⊆ W.powerset)
    (M : Finset V → Finset (Finset V))
    (hm : ∀ X ∈ T, fits H X (M X) ∧ (M X).card = p ∧ S ⊆ (M X).biUnion c) :
    ∑ X ∈ T, score c S (M X) ≤ 2^W.card := by
  have h := matching_retention_label_count W T W.powerset
    (fun X => labels c S (M X)) (fun L Y => readCut H c S Y = L) ht
    (fun _ _ _ _ a b => a.symm.trans b)
    (fun X x => record hne hp hc (mem_powerset.mp (ht x))
      (hm X x).1 (hm X x).2.1 (hm X x).2.2)
  rw [card_powerset] at h
  exact (sum_le_sum fun X x => score_le hc (hm X x).1 S).trans h
