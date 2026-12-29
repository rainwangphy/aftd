import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionOneMixed
import AFTD.Kb.Tcs.MatchingRetentionLabelCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matching_retention_gap_restriction

Topic: combinatorics   Node: b1ef926da48f

Provenance: original. Related work: IN-3305, OP-4566. Shared-coordinate restriction for the disjoint occurrence inequality in arXiv:1801.05471 Lemma 6. Used in the induction on the block budget with prescribed pairs. Experiments 90781, 90800 and 90849.

For any type V with decidable equality, any finite subsets W ⊆ U of V, and any predicates P and Q on finite subsets of V which are monotone under inclusion, both of the following inequalities hold. Write g(S) = gap S (joint P Q), the integer obtained by subtracting the number of subsets X of S having a split X = A ⊔ B with P(A) and Q(B) from the number of X ⊆ S with P(X) and Q(S ∖ X). The conclusion is the conjunction of (1) g(W) ≤ g(U) and (2) for every site i in V outside U, g(W ∪ {i}) − g(W) ≤ g(U ∪ {i}) − g(U). Thus this count gap is both monotone and supermodular on the available ground.
-/

namespace Retain.Gaps
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

abbrev Rel (V : Type) := Finset V → Finset V → Prop

def grows (R : Rel V) : Prop :=
  ∀ ⦃A B C D⦄, A ⊆ C → B ⊆ D → R A B → R C D

noncomputable def reflected (W : Finset V) (R : Rel V) :=
  W.powerset.filter fun X => R X (W \ X)

lemma mem_reflected (X W : Finset V) (R : Rel V) :
    X ∈ reflected W R ↔ X ∈ W.powerset ∧ R X (W \ X) := mem_filter

def split (R : Rel V) (X : Finset V) : Prop :=
  ∃ U ∈ X.powerset, R U (X \ U)

noncomputable def packed (W : Finset V) (R : Rel V) :=
  W.powerset.filter (split R)

noncomputable def gap (W : Finset V) (R : Rel V) : ℤ :=
  ((reflected W R).card : ℤ) - (packed W R).card

def give (i : V) (R : Rel V) : Rel V :=
  fun X Y => R X (insert i Y) ∨ R (insert i X) Y

lemma give_grows (i : V) {R : Rel V} (hR : grows R) :
    grows (give i R) := by
  rintro A B C D ac bd (r|r)
  · exact Or.inl (hR ac (insert_subset_insert i bd) r)
  · exact Or.inr (hR (insert_subset_insert i ac) bd r)

lemma slice {i : V} {W : Finset V} (hi : i ∉ W) (P : Finset V → Prop) :
    ((insert i W).powerset.filter P).card =
      (W.powerset.filter P).card +
      (W.powerset.filter fun X => P (insert i X)).card := by
  rw [card_filter, sum_powerset_insert hi, card_filter, card_filter]

lemma split_insert {i : V} {X : Finset V} (hi : i ∉ X) (R : Rel V) :
    split R (insert i X) ↔ split (give i R) X := by
  constructor
  · rintro ⟨U,hu,r⟩
    rw [powerset_insert] at hu
    rcases mem_union.mp hu with hu | hu
    · rw [insert_sdiff_of_notMem X (notMem_of_mem_powerset_of_notMem hu hi)] at r
      exact ⟨U,hu,Or.inl r⟩
    · obtain ⟨Y, hy, rfl⟩ := mem_image.mp hu
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hi] at r
      exact ⟨Y,hy,Or.inr r⟩
  · rintro ⟨U,hu,r|r⟩
    · refine ⟨U,mem_powerset.mpr ((mem_powerset.mp hu).trans (subset_insert _ _)),?_⟩
      rw [insert_sdiff_of_notMem X (notMem_of_mem_powerset_of_notMem hu hi)]
      exact r
    · refine ⟨insert i U,mem_powerset.mpr (insert_subset_insert i (mem_powerset.mp hu)),?_⟩
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hi]
      exact r

noncomputable def doubled (W : Finset V) (i : V) (R : Rel V) :=
  (reflected W (fun X Y => R X (insert i Y))) ∩
  (reflected W (fun X Y => R (insert i X) Y))

lemma delta {i : V} {W : Finset V} (hi : i ∉ W) (R : Rel V) :
    gap (insert i W) R - gap W R =
      gap W (give i R) + ((doubled W i R).card : ℤ) - (reflected W R).card := by
  let L := reflected W (fun X Y => R X (insert i Y))
  let K := reflected W (fun X Y => R (insert i X) Y)
  have he : (reflected (insert i W) R).card = L.card + K.card := by
    dsimp only [L, K, reflected]
    rw [slice hi]
    congr 1
    · congr 1
      apply filter_congr
      intro X hX
      rw [insert_sdiff_of_notMem W (notMem_of_mem_powerset_of_notMem hX hi)]
    · congr 1
      apply filter_congr
      intro X _
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hi]
  have hu : reflected W (give i R) = L ∪ K := by
    ext X
    simp only [L, K, mem_reflected, give, mem_union]
    tauto
  have hp : (packed (insert i W) R).card = (packed W R).card + (packed W (give i R)).card := by
    unfold packed
    rw [slice hi]
    congr 2
    apply filter_congr
    intro X hx
    exact split_insert (notMem_of_mem_powerset_of_notMem hx hi) R
  have hsum := card_union_add_card_inter L K
  change (gap (insert i W) R - gap W R) =
    gap W (give i R) + ((L ∩ K).card : ℤ) - (reflected W R).card
  unfold gap
  rw [he, hu, hp]
  omega

lemma restrict (W U : Finset V) (h : W ⊆ U) {R : Rel V} (hR : grows R) :
    gap W R ≤ gap U R := by
  suffices ∀ S : Finset V, gap W R ≤ gap (W ∪ S) R by
    simpa only [union_eq_right.mpr h] using this U
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    rw [union_insert]
    by_cases hi : i ∈ W ∪ S
    · rw [insert_eq_of_mem hi]
      exact ih
    have big := delta hi R
    have hx : reflected (W ∪ S) R ⊆ doubled (W ∪ S) i R := by
      intro X hX
      obtain ⟨x,r⟩ := mem_filter.mp hX
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨x,hR (Subset.refl _) (subset_insert _ _) r⟩,
        mem_filter.mpr ⟨x,hR (subset_insert _ _) (Subset.refl _) r⟩⟩
    have hc := card_le_card hx
    have h0 : 0 ≤ gap (W ∪ S) (give i R) := by
      unfold gap
      apply sub_nonneg.mpr
      apply Int.ofNat_le.mpr
      refine le_trans ?_ (le_trans (Retain.Cuts.expand (W ∪ S) (give i R) (give_grows i hR)) ?_)
      · apply card_le_card
        intro X x
        obtain ⟨hx,u,hu,hr⟩ := mem_filter.mp x
        exact mem_filter.mpr ⟨hx,u,hu,hr⟩
      · apply card_le_card
        intro X x
        obtain ⟨hx,hr⟩ := mem_filter.mp x
        exact (mem_reflected _ _ _).mpr ⟨hx,hr⟩
    omega

def joint (P Q : Finset V → Prop) : Rel V := fun X Y => P X ∧ Q Y

omit [DecidableEq V] in
lemma joint_grows {P Q : Finset V → Prop} (hP : Monotone P) (hQ : Monotone Q) :
    grows (joint P Q) := by
  rintro A B C D ac bd ⟨a,b⟩
  exact ⟨hP ac a,hQ bd b⟩

lemma joint_delta {i : V} {W : Finset V} (hi : i ∉ W)
    {P Q : Finset V → Prop} (hP : Monotone P) (hQ : Monotone Q) :
    gap (insert i W) (joint P Q) - gap W (joint P Q) =
      gap W (give i (joint P Q)) := by
  have hd : doubled W i (joint P Q) = reflected W (joint P Q) := by
    ext X
    simp only [doubled, mem_inter, mem_reflected, joint]
    exact ⟨fun ⟨⟨x,a,_⟩,⟨_,_,b⟩⟩ => ⟨x,a,b⟩, fun ⟨x,a,b⟩ =>
      ⟨⟨x,a,hQ (subset_insert _ _) b⟩,⟨x,hP (subset_insert _ _) a,b⟩⟩⟩
  rw [delta hi, hd, add_sub_cancel_right]

end Retain.Gaps

open Retain.Gaps in
theorem matching_retention_gap_restriction {V : Type} [DecidableEq V]
    (W U : Finset V) (h : W ⊆ U) (P Q : Finset V → Prop)
    (hP : Monotone P) (hQ : Monotone Q) :
    gap W (joint P Q) ≤ gap U (joint P Q) ∧
    ∀ i ∉ U, gap (insert i W) (joint P Q) - gap W (joint P Q) ≤
      gap (insert i U) (joint P Q) - gap U (joint P Q) := by
  have hm := joint_grows hP hQ
  refine ⟨Retain.Gaps.restrict W U h hm, ?_⟩
  intro i hi
  have hw : i ∉ W := fun r => hi (h r)
  rw [joint_delta hw hP hQ, joint_delta hi hP hQ]
  exact Retain.Gaps.restrict W U h (give_grows i hm)
